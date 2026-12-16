/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Numerics

/-!
# Zero-Mean Periodic Factorial-Ratio Majorant and Analytic Stirling Crossover

Constructs a period-60 zero-mean rational step function `step60Q : ℕ → ℚ` over the 12 divisors of
`60` that is nonnegative everywhere (`0 ≤ step60Q x`), majorizes the low-multiplicity deficit
`rho * k - tameGain k` for all `1 ≤ k < 60`, lifts via Legendre's formula (`padicValNat_factorial`)
to an exact linear combination of `Real.log ((n / d)!)` via `HasPrimeSum.factorization`, and
proves via elementary two-sided Stirling bounds that the non-Archimedean cyclic-cover gain strictly
exceeds the Archimedean plus spectral budget for every `n ≥ 25000`.
-/

noncomputable section
set_option autoImplicit false

namespace JSP000328

open Real Nat OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape

/-- Spectral parameter `q = 7 / 2 = 3.5`. -/
def q0 : ℝ := 7 / 2

/-- Uniform asymptotic slope `ρ = 2347 / 10000 = 0.2347 > 1 / 6`. -/
def rhoQ : ℚ := 2347 / 10000

/-- Real cast of `rhoQ`. -/
def rho : ℝ := 2347 / 10000

lemma rho_eq_cast : rho = (rhoQ : ℝ) := by
  unfold rho rhoQ
  norm_num

/-- Period-60 zero-mean rational step function over the 12 divisors of `60`. -/
def step60Q (x : ℕ) : ℚ :=
  (7367 / 10000 : ℚ) * (x / 1 : ℕ) +
  (-501 / 500 : ℚ) * (x / 2 : ℕ) +
  (-903 / 1250 : ℚ) * (x / 3 : ℕ) +
  (1199 / 10000 : ℚ) * (x / 4 : ℕ) +
  (-7 / 20 : ℚ) * (x / 5 : ℕ) +
  (191 / 400 : ℚ) * (x / 6 : ℕ) +
  (-41 / 500 : ℚ) * (x / 10 : ℕ) +
  (-923 / 2500 : ℚ) * (x / 12 : ℕ) +
  (-193 / 10000 : ℚ) * (x / 15 : ℕ) +
  (-1429 / 10000 : ℚ) * (x / 20 : ℕ) +
  (59 / 125 : ℚ) * (x / 30 : ℕ) +
  (-419 / 2500 : ℚ) * (x / 60 : ℕ)

lemma step60Q_zero : step60Q 0 = 0 := by
  simp [step60Q]

lemma step60Q_add_60 (x : ℕ) : step60Q (x + 60) = step60Q x := by
  have h1 : (x + 60) / 1 = x / 1 + 60 := by omega
  have h2 : (x + 60) / 2 = x / 2 + 30 := by omega
  have h3 : (x + 60) / 3 = x / 3 + 20 := by omega
  have h4 : (x + 60) / 4 = x / 4 + 15 := by omega
  have h5 : (x + 60) / 5 = x / 5 + 12 := by omega
  have h6 : (x + 60) / 6 = x / 6 + 10 := by omega
  have h10 : (x + 60) / 10 = x / 10 + 6 := by omega
  have h12 : (x + 60) / 12 = x / 12 + 5 := by omega
  have h15 : (x + 60) / 15 = x / 15 + 4 := by omega
  have h20 : (x + 60) / 20 = x / 20 + 3 := by omega
  have h30 : (x + 60) / 30 = x / 30 + 2 := by omega
  have h60 : (x + 60) / 60 = x / 60 + 1 := by omega
  unfold step60Q
  rw [h1, h2, h3, h4, h5, h6, h10, h12, h15, h20, h30, h60]
  push_cast
  ring

private lemma step60Q_add_mul_60 (r : ℕ) : ∀ q : ℕ, step60Q (r + 60 * q) = step60Q r
  | 0 => by simp
  | q + 1 => by
    rw [show r + 60 * (q + 1) = (r + 60 * q) + 60 by omega, step60Q_add_60]
    exact step60Q_add_mul_60 r q

lemma step60Q_mod_60 (x : ℕ) : step60Q x = step60Q (x % 60) := by
  have hx : x = x % 60 + 60 * (x / 60) := (Nat.mod_add_div x 60).symm
  conv_lhs => rw [hx]
  exact step60Q_add_mul_60 (x % 60) (x / 60)

private lemma step60Q_fin60_nonneg : ∀ r : Fin 60, (0 : ℚ) ≤ step60Q r.val := by
  intro r
  fin_cases r <;> norm_num [step60Q]

lemma step60Q_nonneg (x : ℕ) : (0 : ℚ) ≤ step60Q x := by
  rw [step60Q_mod_60 x]
  exact step60Q_fin60_nonneg ⟨x % 60, Nat.mod_lt x (by decide)⟩

/-- Average tame gain at multiplicity `k` on `Shape.hex` at `q = 7/2`. -/
def tameGain (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then -1 / 2
  else if k = 2 then 0
  else
    (score q0 (Shape.hex.weightLog true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) +
     score q0 (Shape.hex.weightLog false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)) / 2

lemma tameGain_ge_of_lt_60 {k : ℕ} (hk : k < 60) :
    rho * (k : ℝ) - (step60Q k : ℝ) ≤ tameGain k := by
  interval_cases k
  · simp [rho, step60Q, tameGain]
  · simp only [rho, step60Q, tameGain]; norm_num
  · simp only [rho, step60Q, tameGain]; norm_num
  all_goals
    simp only [rho, step60Q, tameGain, score, Shape.weightLog, q0,
       Nat.reduceEqDiff, ↓reduceIte]
    push_cast
    beal_num

lemma scaled_rate_60_bounds :
    let jT := score q0 (Shape.hex.weightLog true) 1 (29 / 30)
    let jF := score q0 (Shape.hex.weightLog false) 1 (29 / 30)
    0 ≤ jT ∧ 0 ≤ jF ∧ rho ≤ (jT + jF) / 4 ∧ (3 * jT + jF) / 4 - 1 / 2 ≤ 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [rho, q0, score, Shape.weightLog]; beal_num)

/-- Weighted valuation combination of `⌊n / d⌋!` corresponding to `step60Q`. -/
def step60Val (n p : ℕ) : ℝ :=
  (7367 / 10000 : ℝ) * (((n / 1)!).factorization p : ℝ) +
  (-501 / 500 : ℝ) * (((n / 2)!).factorization p : ℝ) +
  (-903 / 1250 : ℝ) * (((n / 3)!).factorization p : ℝ) +
  (1199 / 10000 : ℝ) * (((n / 4)!).factorization p : ℝ) +
  (-7 / 20 : ℝ) * (((n / 5)!).factorization p : ℝ) +
  (191 / 400 : ℝ) * (((n / 6)!).factorization p : ℝ) +
  (-41 / 500 : ℝ) * (((n / 10)!).factorization p : ℝ) +
  (-923 / 2500 : ℝ) * (((n / 12)!).factorization p : ℝ) +
  (-193 / 10000 : ℝ) * (((n / 15)!).factorization p : ℝ) +
  (-1429 / 10000 : ℝ) * (((n / 20)!).factorization p : ℝ) +
  (59 / 125 : ℝ) * (((n / 30)!).factorization p : ℝ) +
  (-419 / 2500 : ℝ) * (((n / 60)!).factorization p : ℝ)

/-- Weighted logarithm combination of `⌊n / d⌋!` corresponding to `step60Q`. -/
def step60LogFact (n : ℕ) : ℝ :=
  (7367 / 10000 : ℝ) * Real.log (((n / 1)! : ℕ) : ℝ) +
  (-501 / 500 : ℝ) * Real.log (((n / 2)! : ℕ) : ℝ) +
  (-903 / 1250 : ℝ) * Real.log (((n / 3)! : ℕ) : ℝ) +
  (1199 / 10000 : ℝ) * Real.log (((n / 4)! : ℕ) : ℝ) +
  (-7 / 20 : ℝ) * Real.log (((n / 5)! : ℕ) : ℝ) +
  (191 / 400 : ℝ) * Real.log (((n / 6)! : ℕ) : ℝ) +
  (-41 / 500 : ℝ) * Real.log (((n / 10)! : ℕ) : ℝ) +
  (-923 / 2500 : ℝ) * Real.log (((n / 12)! : ℕ) : ℝ) +
  (-193 / 10000 : ℝ) * Real.log (((n / 15)! : ℕ) : ℝ) +
  (-1429 / 10000 : ℝ) * Real.log (((n / 20)! : ℕ) : ℝ) +
  (59 / 125 : ℝ) * Real.log (((n / 30)! : ℕ) : ℝ) +
  (-419 / 2500 : ℝ) * Real.log (((n / 60)! : ℕ) : ℝ)

lemma hasPrimeSum_step60Val (n : ℕ) :
    HasPrimeSum (fun p : Nat.Primes => step60Val n p.val) (step60LogFact n) := by
  unfold step60Val step60LogFact
  exact (((((((((((((HasPrimeSum.factorization ((n / 1)!)).const_mul (7367 / 10000)).add
    ((HasPrimeSum.factorization ((n / 2)!)).const_mul (-501 / 500))).add
    ((HasPrimeSum.factorization ((n / 3)!)).const_mul (-903 / 1250))).add
    ((HasPrimeSum.factorization ((n / 4)!)).const_mul (1199 / 10000))).add
    ((HasPrimeSum.factorization ((n / 5)!)).const_mul (-7 / 20))).add
    ((HasPrimeSum.factorization ((n / 6)!)).const_mul (191 / 400))).add
    ((HasPrimeSum.factorization ((n / 10)!)).const_mul (-41 / 500))).add
    ((HasPrimeSum.factorization ((n / 12)!)).const_mul (-923 / 2500))).add
    ((HasPrimeSum.factorization ((n / 15)!)).const_mul (-193 / 10000))).add
    ((HasPrimeSum.factorization ((n / 20)!)).const_mul (-1429 / 10000))).add
    ((HasPrimeSum.factorization ((n / 30)!)).const_mul (59 / 125))).add
    ((HasPrimeSum.factorization ((n / 60)!)).const_mul (-419 / 2500)))

private lemma fact_factorization_sum_div (n d p b : ℕ) [hp : Fact p.Prime]
    (hb : Nat.log p n < b) :
    ((((n / d)!).factorization p : ℕ) : ℝ) =
      ∑ i ∈ Finset.Ico 1 b, (((n / p ^ i) / d : ℕ) : ℝ) := by
  rw [Nat.factorization_def _ hp.out]
  have hlog : Nat.log p (n / d) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hb
  rw [padicValNat_factorial hlog, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]

lemma step60Val_eq_sum (n : ℕ) (p : Nat.Primes) :
    step60Val n p.val =
      ∑ i ∈ Finset.Ico 1 (Nat.log p.val n + 2), (step60Q (n / p.val ^ i) : ℝ) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hb : Nat.log p.val n < Nat.log p.val n + 2 := by omega
  unfold step60Val
  simp only [fact_factorization_sum_div n _ p.val (Nat.log p.val n + 2) hb, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [step60Q]
  push_cast
  ring

lemma step60Val_nonneg (n : ℕ) (p : Nat.Primes) : 0 ≤ step60Val n p.val := by
  rw [step60Val_eq_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  exact_mod_cast step60Q_nonneg (n / p.val ^ i)

lemma step60Q_div_le_step60Val (n : ℕ) (p : Nat.Primes) :
    (step60Q (n / p.val) : ℝ) ≤ step60Val n p.val := by
  rw [step60Val_eq_sum]
  have hmem : 1 ∈ Finset.Ico 1 (Nat.log p.val n + 2) := by
    simp
  have hle := Finset.single_le_sum
    (f := fun i => (step60Q (n / p.val ^ i) : ℝ))
    (fun i _ => by exact_mod_cast step60Q_nonneg (n / p.val ^ i))
    hmem
  simpa only [pow_one] using hle

lemma fact_factorization_eq_div_of_lt_sq {n : ℕ} (p : Nat.Primes) (hlt : n < p.val ^ 2) :
    (n !).factorization p.val = n / p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [Nat.factorization_def _ p.property]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hb' : Nat.log p.val n < 2 :=
      (Nat.log_lt_iff_lt_pow p.property.one_lt hn).mpr hlt
    rw [padicValNat_factorial hb']
    simp

/-! ## Elementary Two-Sided Stirling Bounds and Analytic Crossover at `n ≥ 25000` -/

lemma log_factorial_ge (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + 1 ≤ Real.log ((m ! : ℕ) : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfm : ((m ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (show m + 1 ≠ 0 by omega)) hfm, Nat.cast_add, Nat.cast_one]
    have hlog : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
      rwa [hsub] at h
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
    have hmul : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
      calc (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))
          ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog hm_pos.le
        _ = 1 := mul_one_div_cancel hm_pos.ne'
    linarith

lemma log_factorial_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((m ! : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
    beal_num
  | succ m hm ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hfm : ((m ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (show m + 1 ≠ 0 by omega)) hfm, Nat.cast_add, Nat.cast_one]
    have hlog : Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ -1 / ((m : ℝ) + 2) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm2_pos)
      have hsub : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -1 / ((m : ℝ) + 2) := by
        field_simp; ring
      rwa [hsub] at h
    rw [Real.log_div hm1_pos.ne' hm2_pos.ne'] at hlog
    have hmul : 1 ≤ ((m : ℝ) + 2) * (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog hm2_pos.le
      have h2 : ((m : ℝ) + 2) * (-1 / ((m : ℝ) + 2)) = -1 := by field_simp
      rw [h2] at h1
      linarith
    have hcast : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [hcast]
    linarith

/-- Upper bound on `log (⌊n / d⌋!)` in terms of `n / d` and `log n`. -/
private lemma log_div_fact_upper {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    Real.log ((((n / d)! : ℕ) : ℝ)) ≤
      ((n : ℝ) / d) * Real.log n - ((n : ℝ) / d) * Real.log d - (n : ℝ) / d +
        Real.log n - Real.log d + 2 + (d : ℝ) / n := by
  have hm1 : 1 ≤ n / d := Nat.div_pos hdn (by omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnd_pos : (0 : ℝ) < (n : ℝ) / d := div_pos hn_pos hd_pos
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hgt : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
    have hmod : (n % d : ℕ) < d := Nat.mod_lt n (by omega)
    have hdiv := Nat.div_add_mod n d
    have hdivR : (d : ℝ) * (n / d : ℕ) + (n % d : ℕ) = n := by exact_mod_cast hdiv
    have hmodR : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hmod.le
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have h1 : Real.log ((((n / d)! : ℕ) : ℝ)) ≤
      (((n / d : ℕ) : ℝ) + 1) * Real.log (((n / d : ℕ) : ℝ) + 1) - ((n / d : ℕ) : ℝ) :=
    log_factorial_le (n / d) hm1
  have hlog_mono : Real.log (((n / d : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) / d + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_one : Real.log ((n : ℝ) / d + 1) ≤ Real.log n - Real.log d + (d : ℝ) / n := by
    have heq : (n : ℝ) / d + 1 = ((n : ℝ) / d) * (1 + (d : ℝ) / n) := by field_simp
    rw [heq, Real.log_mul hnd_pos.ne' (by positivity), Real.log_div hn_pos.ne' hd_pos.ne']
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (d : ℝ) / n by positivity)
    linarith
  have hlog_nonneg : 0 ≤ Real.log (((n / d : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (n / d : ℕ) := by exact_mod_cast hm1
      linarith)
  have hprod : (((n / d : ℕ) : ℝ) + 1) * Real.log (((n / d : ℕ) : ℝ) + 1) ≤
      ((n : ℝ) / d + 1) * (Real.log n - Real.log d + (d : ℝ) / n) := by
    calc (((n / d : ℕ) : ℝ) + 1) * Real.log (((n / d : ℕ) : ℝ) + 1)
        ≤ ((n : ℝ) / d + 1) * Real.log (((n / d : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
      _ ≤ ((n : ℝ) / d + 1) * (Real.log n - Real.log d + (d : ℝ) / n) :=
          mul_le_mul_of_nonneg_left (hlog_mono.trans hlog_one) (by positivity)
  have hexpand : ((n : ℝ) / d + 1) * (Real.log n - Real.log d + (d : ℝ) / n) =
      ((n : ℝ) / d) * Real.log n - ((n : ℝ) / d) * Real.log d + 1 +
        Real.log n - Real.log d + (d : ℝ) / n := by
    have : ((n : ℝ) / d) * ((d : ℝ) / n) = 1 := by field_simp
    linear_combination this
  linarith

/-- Lower bound on `log (⌊n / d⌋!)` in terms of `n / d` and `log n` when `3 * d ≤ n`. -/
private lemma log_div_fact_lower {n d : ℕ} (hd : 1 ≤ d) (hdn : 3 * d ≤ n) :
    ((n : ℝ) / d) * Real.log n - ((n : ℝ) / d) * Real.log d - (n : ℝ) / d -
        Real.log n + Real.log d - 1 + (2 * (d : ℝ)) / n ≤
      Real.log ((((n / d)! : ℕ) : ℝ)) := by
  have hm3 : 3 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr hdn
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnd_pos : (0 : ℝ) < (n : ℝ) / d := div_pos hn_pos hd_pos
  have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hgt : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
    have hmod : (n % d : ℕ) < d := Nat.mod_lt n (by omega)
    have hdiv := Nat.div_add_mod n d
    have hdivR : (d : ℝ) * (n / d : ℕ) + (n % d : ℕ) = n := by exact_mod_cast hdiv
    have hmodR : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hmod.le
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have h1 : ((n / d : ℕ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) - ((n / d : ℕ) : ℝ) + 1 ≤
      Real.log ((((n / d)! : ℕ) : ℝ)) :=
    log_factorial_ge (n / d) (by omega)
  have hm_ge3 : (3 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hm3
  have hlog_nonneg : 0 ≤ Real.log ((n / d : ℕ) : ℝ) :=
    Real.log_nonneg (by linarith)
  have hnd1_pos : 0 < (n : ℝ) / d - 1 := by
    have h3d : (3 : ℝ) * d ≤ n := by exact_mod_cast hdn
    rw [sub_pos, one_lt_div hd_pos]
    linarith
  have hlog_lo : Real.log n - Real.log d - (2 * (d : ℝ)) / n ≤ Real.log ((n / d : ℕ) : ℝ) := by
    have hm_ge : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := hgt
    have hlog1 : Real.log ((n : ℝ) / d - 1) ≤ Real.log ((n / d : ℕ) : ℝ) :=
      Real.log_le_log hnd1_pos hm_ge
    have heq : (n : ℝ) / d - 1 = ((n : ℝ) / d) * ((n - (d : ℝ)) / n) := by field_simp
    have hnd_sub_pos : 0 < (n : ℝ) - d := by
      have : (3 : ℝ) * d ≤ n := by exact_mod_cast hdn
      linarith
    rw [heq, Real.log_mul hnd_pos.ne' (div_pos hnd_sub_pos hn_pos).ne',
      Real.log_div hn_pos.ne' hd_pos.ne'] at hlog1
    have hinv : Real.log ((n : ℝ) / (n - d)) ≤ (d : ℝ) / (n - d) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hnd_sub_pos)
      have hsub : (n : ℝ) / (n - d) - 1 = (d : ℝ) / (n - d) := by field_simp; ring
      rwa [hsub] at h
    rw [Real.log_div hn_pos.ne' hnd_sub_pos.ne'] at hinv
    have h2 : (d : ℝ) / (n - d) ≤ (2 * (d : ℝ)) / n := by
      rw [div_le_div_iff₀ hnd_sub_pos hn_pos]
      have : (3 : ℝ) * d ≤ n := by exact_mod_cast hdn
      nlinarith
    have hlog_ratio : -((2 * (d : ℝ)) / n) ≤ Real.log (((n : ℝ) - d) / n) := by
      rw [Real.log_div hnd_sub_pos.ne' hn_pos.ne']
      linarith
    linarith
  have hprod : ((n : ℝ) / d - 1) * (Real.log n - Real.log d - (2 * (d : ℝ)) / n) ≤
      ((n / d : ℕ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    calc ((n : ℝ) / d - 1) * (Real.log n - Real.log d - (2 * (d : ℝ)) / n)
        ≤ ((n : ℝ) / d - 1) * Real.log ((n / d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_lo hnd1_pos.le
      _ ≤ ((n / d : ℕ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hgt hlog_nonneg
  have hexpand : ((n : ℝ) / d - 1) * (Real.log n - Real.log d - (2 * (d : ℝ)) / n) =
      ((n : ℝ) / d) * Real.log n - ((n : ℝ) / d) * Real.log d - 2 -
        Real.log n + Real.log d + (2 * (d : ℝ)) / n := by
    have : ((n : ℝ) / d) * ((2 * (d : ℝ)) / n) = 2 := by field_simp
    linear_combination -this
  linarith

/-- Main closed-form analytic inequality: for all `n ≥ 25000`, the non-Archimedean prime-sum lower
bound strictly exceeds the Archimedean plus spectral budget on `Shape.hex` at `q = 7/2`. -/
theorem analytic_lhs_gt_rhs {n : ℕ} (hn : 25000 ≤ n) :
    (5 / 6 : ℝ) * Real.log 2 + Real.log ((n ! : ℕ) : ℝ) / 6 +
        Shape.hex.delta + max 0 (Real.log 6 + budget q0) <
      rho * (Real.log ((n ! : ℕ) : ℝ) - Real.log 4) - step60LogFact n - Real.log 3 := by
  -- Combine `rho - 1/6` and the `d = 1` term `(7367 / 10000) * log (n!)`:
  -- `(rho - 1/6 - 7367/10000) = -1506 / 3000 = -251 / 500`? Compute exact fraction:
  -- `2347/10000 - 7367/10000 - 1/6 = -5020/10000 - 1/6 = -251/500 - 1/6 = -1003/1500 < 0`!
  have hu1 := log_div_fact_upper (n := n) (d := 1) (by omega) (by omega)
  have hl2 := log_div_fact_lower (n := n) (d := 2) (by omega) (by omega)
  have hl3 := log_div_fact_lower (n := n) (d := 3) (by omega) (by omega)
  have hu4 := log_div_fact_upper (n := n) (d := 4) (by omega) (by omega)
  have hl5 := log_div_fact_lower (n := n) (d := 5) (by omega) (by omega)
  have hu6 := log_div_fact_upper (n := n) (d := 6) (by omega) (by omega)
  have hl10 := log_div_fact_lower (n := n) (d := 10) (by omega) (by omega)
  have hl12 := log_div_fact_lower (n := n) (d := 12) (by omega) (by omega)
  have hl15 := log_div_fact_lower (n := n) (d := 15) (by omega) (by omega)
  have hl20 := log_div_fact_lower (n := n) (d := 20) (by omega) (by omega)
  have hu30 := log_div_fact_upper (n := n) (d := 30) (by omega) (by omega)
  have hl60 := log_div_fact_lower (n := n) (d := 60) (by omega) (by omega)
  have hd1 : ((n / 1)! : ℕ) = n ! := by simp
  -- Combine into a single linear combination eliminating all `log ((n / d)!)` terms:
  have hcomb :
      (2041 / 30000 : ℝ) * ((n : ℝ) * Real.log n) +
      (((-2041 / 30000 : ℝ)
        - (501 / 1000 : ℝ) * Real.log 2
        - (903 / 3750 : ℝ) * Real.log 3
        + (1199 / 40000 : ℝ) * Real.log 4
        - (7 / 100 : ℝ) * Real.log 5
        + (191 / 2400 : ℝ) * Real.log 6
        - (41 / 5000 : ℝ) * Real.log 10
        - (923 / 30000 : ℝ) * Real.log 12
        - (193 / 150000 : ℝ) * Real.log 15
        - (1429 / 200000 : ℝ) * Real.log 20
        + (59 / 3750 : ℝ) * Real.log 30
        - (419 / 150000 : ℝ) * Real.log 60) * (n : ℝ)) -
      (34451 / 7500 : ℝ) * Real.log n - 5 ≤
      (rho - 1 / 6) * Real.log ((n ! : ℕ) : ℝ) - step60LogFact n := by
    unfold rho step60LogFact
    rw [hd1] at hu1 ⊢
    push_cast at hu1 hl2 hl3 hu4 hl5 hu6 hl10 hl12 hl15 hl20 hu30 hl60
    simp only [Real.log_one, mul_zero, sub_zero, div_one] at hu1
    have hconst :
        (-5 : ℝ) ≤
          (-1003 / 1500) * 2 +
          (501 / 500) * (Real.log 2 - 1) +
          (903 / 1250) * (Real.log 3 - 1) -
          (1199 / 10000) * (2 - Real.log 4) +
          (7 / 20) * (Real.log 5 - 1) -
          (191 / 400) * (2 - Real.log 6) +
          (41 / 500) * (Real.log 10 - 1) +
          (923 / 2500) * (Real.log 12 - 1) +
          (193 / 10000) * (Real.log 15 - 1) +
          (1429 / 10000) * (Real.log 20 - 1) -
          (59 / 125) * (2 - Real.log 30) +
          (419 / 2500) * (Real.log 60 - 1) := by
      beal_num
    have hinv_coeff :
        (0 : ℝ) ≤
          (-1003 / 1500) * (1 / (n : ℝ)) +
          (501 / 500) * ((2 * 2) / (n : ℝ)) +
          (903 / 1250) * ((2 * 3) / (n : ℝ)) -
          (1199 / 10000) * (4 / (n : ℝ)) +
          (7 / 20) * ((2 * 5) / (n : ℝ)) -
          (191 / 400) * (6 / (n : ℝ)) +
          (41 / 500) * ((2 * 10) / (n : ℝ)) +
          (923 / 2500) * ((2 * 12) / (n : ℝ)) +
          (193 / 10000) * ((2 * 15) / (n : ℝ)) +
          (1429 / 10000) * ((2 * 20) / (n : ℝ)) -
          (59 / 125) * (30 / (n : ℝ)) +
          (419 / 2500) * ((2 * 60) / (n : ℝ)) := by
      have : (-1003 / 1500 : ℝ) * (1 / (n : ℝ)) +
          (501 / 500) * ((2 * 2) / (n : ℝ)) +
          (903 / 1250) * ((2 * 3) / (n : ℝ)) -
          (1199 / 10000) * (4 / (n : ℝ)) +
          (7 / 20) * ((2 * 5) / (n : ℝ)) -
          (191 / 400) * (6 / (n : ℝ)) +
          (41 / 500) * ((2 * 10) / (n : ℝ)) +
          (923 / 2500) * ((2 * 12) / (n : ℝ)) +
          (193 / 10000) * ((2 * 15) / (n : ℝ)) +
          (1429 / 10000) * ((2 * 20) / (n : ℝ)) -
          (59 / 125) * (30 / (n : ℝ)) +
          (419 / 2500) * ((2 * 60) / (n : ℝ)) =
          (229327 / 7500) * (1 / (n : ℝ)) := by ring
      rw [this]
      positivity
    linarith
  have hnR : (25000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog25 : Real.log 25000 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hnR
  have hlogn_pos : 0 ≤ Real.log (n : ℝ) :=
    (Real.log_nonneg (by norm_num)).trans hlog25
  have hsplit_log : (34451 / 7500 : ℝ) * Real.log n ≤
      (34451 / 187500000 : ℝ) * ((n : ℝ) * Real.log n) := by
    have h1 := mul_le_mul_of_nonneg_right hnR hlogn_pos
    linarith
  have hsplit_n :
      (12721799 / 187500000 : ℝ) * ((n : ℝ) * Real.log 25000) ≤
        (12721799 / 187500000 : ℝ) * ((n : ℝ) * Real.log n) := by
    have hn0 : (0 : ℝ) ≤ n := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog25 hn0) (by norm_num)
  have hslope :
      (0.0004 : ℝ) ≤
        (12721799 / 187500000 : ℝ) * Real.log 25000 +
        ((-2041 / 30000 : ℝ)
          - (501 / 1000 : ℝ) * Real.log 2
          - (903 / 3750 : ℝ) * Real.log 3
          + (1199 / 40000 : ℝ) * Real.log 4
          - (7 / 100 : ℝ) * Real.log 5
          + (191 / 2400 : ℝ) * Real.log 6
          - (41 / 5000 : ℝ) * Real.log 10
          - (923 / 30000 : ℝ) * Real.log 12
          - (193 / 150000 : ℝ) * Real.log 15
          - (1429 / 200000 : ℝ) * Real.log 20
          + (59 / 3750 : ℝ) * Real.log 30
          - (419 / 150000 : ℝ) * Real.log 60) := by
    beal_num
  have hrhs_num :
      rho * Real.log 4 + Real.log 3 + (5 / 6 : ℝ) * Real.log 2 +
        Shape.hex.delta + max 0 (Real.log 6 + budget q0) + 5 < 10 := by
    simp only [rho, q0, Shape.delta, Shape.e, budget]
    beal_num
  have hprod_slope := mul_le_mul_of_nonneg_right hslope (show (0 : ℝ) ≤ n by linarith)
  linarith

end JSP000328
