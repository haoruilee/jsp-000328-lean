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
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Jets.Peel
import JSP000328.FactorialStep

/-!
# Symmetric Degree-Six Cyclic-Cover Exclusion of Brocard Solutions for `n ≥ 25000`

Specializes OpenAI's global cyclic-cover spectral height inequality
(`OAI.NumberTheory.Beal.Cyclic.global_of_spectral` instantiated with
`OAI.NumberTheory.Beal.Spectral.inequality` and `OAI.NumberTheory.Beal.Cyclic.localBridge`) on
`Shape.hex` (`n = 3`) to the symmetric two-point packet
`t₀ = (y + x) / (y - x)` and `t₁ = -t₀ = -(y + x) / (y - x)` associated with any hypothetical
solution `n ! + 1 = m ^ 2` (`n ≥ 25000`), where `A = (m - 1) / 2`, `J = (m + 1) / 2`,
`J - A = 1`, `4 * (A * J) = n !`, `x ^ 2 = A`, and `y ^ 2 = J`.

Because `t₁ = -t₀`, at every prime `p ∣ A * J` one point of `{t₀, t₁}` lies near `+1` (`short = true`)
and the other lies near `-1` (`short = false`) with identical jet proximity `k_p / 2`, making the
averaged local gain completely independent of how `n ! / 4` splits between the coprime factors `A`
and `J`. Combining with `JSP000328.analytic_lhs_gt_rhs` rules out all solutions for `n ≥ 25000`.
-/

noncomputable section
set_option autoImplicit false

namespace JSP000328

open Real Nat OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape

/-! ## Algebraic Factorization of Brocard's Equation -/

private lemma brocard_factor {n m : ℕ} (hn : 4 ≤ n) (hm : n ! + 1 = m ^ 2) :
    ∃ A J : ℕ,
      2 ≤ A ∧ J = A + 1 ∧ Nat.Coprime A J ∧
      4 * (A * J) = n ! ∧ 2 * J ^ 2 ≤ n ! ∧
      Real.log (((A * J : ℕ) : ℝ)) = Real.log ((n ! : ℕ) : ℝ) - Real.log 4 := by
  have hdvd4 : 24 ∣ n ! := by
    have h4 : 4 ! = 24 := by decide
    rw [← h4]
    exact Nat.factorial_dvd_factorial hn
  obtain ⟨q, hq⟩ := hdvd4
  have hmod2 : m % 2 = 1 := by
    by_contra hne
    have hev : m % 2 = 0 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    rw [hq, show (2 * k) ^ 2 = 4 * (k * k) by ring] at hm
    omega
  have hm5 : 5 ≤ m := by
    have hpos : 1 ≤ q := by
      have : 0 < n ! := Nat.factorial_pos n
      omega
    nlinarith
  let A : ℕ := (m - 1) / 2
  let J : ℕ := (m + 1) / 2
  have h2A : 2 * A = m - 1 := by dsimp [A]; omega
  have h2J : 2 * J = m + 1 := by dsimp [J]; omega
  have hA2 : 2 ≤ A := by omega
  have hJA : J = A + 1 := by omega
  have hcop : Nat.Coprime A J := by
    rw [hJA]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right A)
  have h4AJ : 4 * (A * J) = n ! := by
    have hsq : (2 * A) * (2 * J) = n ! := by
      rw [h2A, h2J]
      zify [show 1 ≤ m by omega] at hm ⊢
      linarith
    linarith
  have h2Jsq : 2 * J ^ 2 ≤ n ! := by
    rw [← h4AJ, hJA]
    nlinarith
  have hAJ_pos : (0 : ℝ) < ((A * J : ℕ) : ℝ) := by
    have : 0 < A * J := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hlog : Real.log (((A * J : ℕ) : ℝ)) = Real.log ((n ! : ℕ) : ℝ) - Real.log 4 := by
    have hcast : ((n ! : ℕ) : ℝ) = 4 * ((A * J : ℕ) : ℝ) := by exact_mod_cast h4AJ.symm
    rw [hcast, Real.log_mul (by norm_num) hAJ_pos.ne']
    ring
  exact ⟨A, J, hA2, hJA, hcop, h4AJ, h2Jsq, hlog⟩

/-! ## Four-Element Galois- and Inverse-Stable Envelope -/

private lemma brocard_envelope {A J : ℕ} {w x y : Qbar}
    (hA : 1 ≤ A) (hJ : J = A + 1)
    (hx : x ^ 2 = (A : Qbar)) (hy : y ^ 2 = (J : Qbar)) :
    ∃ R : Finset Qbar,
      0 < R.card ∧ R.card ≤ 4 ∧
      (y + x) / (y - x) ∈ R ∧ (-(y + x)) / (y - x) ∈ R ∧
      inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  have hprod : (y + x) * (y - x) = 1 := by
    calc (y + x) * (y - x) = y ^ 2 - x ^ 2 := by ring
      _ = (J : Qbar) - (A : Qbar) := by rw [hy, hx]
      _ = 1 := by rw [hJ]; push_cast; ring
  have hypx_ne : y + x ≠ 0 := fun h => by simp [h] at hprod
  have hymx_ne : y - x ≠ 0 := fun h => by simp [h] at hprod
  have hx_ne : x ≠ 0 := by
    rintro rfl
    have : (A : Qbar) = 0 := by simpa using hx.symm
    have hA0 : A = 0 := Nat.cast_eq_zero.mp this
    omega
  have hy_ne : y ≠ 0 := by
    rintro rfl
    have : (J : Qbar) = 0 := by simpa using hy.symm
    have hJ0 : J = 0 := Nat.cast_eq_zero.mp this
    omega
  have h2_ne : (2 : Qbar) ≠ 0 := two_ne_zero
  let t0 : Qbar := (y + x) / (y - x)
  have ht0_ne0 : t0 ≠ 0 := div_ne_zero hypx_ne hymx_ne
  have ht0_ne1 : t0 ≠ 1 := by
    dsimp [t0]
    intro heq
    have h1 : y + x = y - x := (div_eq_one_iff_eq hymx_ne).mp heq
    apply mul_ne_zero h2_ne hx_ne
    linear_combination h1
  have ht0_nem1 : t0 ≠ -1 := by
    dsimp [t0]
    intro heq
    have h1 : y + x = -1 * (y - x) := (div_eq_iff hymx_ne).mp heq
    apply mul_ne_zero h2_ne hy_ne
    linear_combination h1
  have hni : (-t0)⁻¹ = -(t0⁻¹) :=
    inv_eq_of_mul_eq_one_right (by
      calc (-t0) * (-(t0⁻¹)) = t0 * t0⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ ht0_ne0)
  let R : Finset Qbar := {t0, t0⁻¹, -t0, -(t0⁻¹)}
  have hmem0 : t0 ∈ R := by simp [R]
  have hmem1 : (-(y + x)) / (y - x) ∈ R := by
    have : (-(y + x)) / (y - x) = -t0 := neg_div (y - x) (y + x)
    rw [this]
    simp [R]
  have hcard_pos : 0 < R.card := Finset.card_pos.mpr ⟨t0, hmem0⟩
  have hcard_le : R.card ≤ 4 := by
    dsimp [R]
    calc ({t0, t0⁻¹, -t0, -(t0⁻¹)} : Finset Qbar).card
        ≤ ({t0⁻¹, -t0, -(t0⁻¹)} : Finset Qbar).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({-t0, -(t0⁻¹)} : Finset Qbar).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({-(t0⁻¹)} : Finset Qbar).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  refine ⟨R, hcard_pos, hcard_le, hmem0, hmem1, ?_, ?_⟩
  · intro z hz σ
    have hfix_x : σ x = x ∨ σ x = -x := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hx, map_natCast]
    have hfix_y : σ y = y ∨ σ y = -y := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hy, map_natCast]
    have hσt : σ t0 = t0 ∨ σ t0 = t0⁻¹ := by
      dsimp [t0]
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases hfix_x with hx' | hx' <;> rcases hfix_y with hy' | hy' <;> rw [hx', hy']
      · exact Or.inl rfl
      · right
        rw [show -y + x = -(y - x) by ring, show -y - x = -(y + x) by ring, neg_div_neg_eq]
      · right
        rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left
        rw [show -y + -x = -(y + x) by ring, show -y - -x = -(y - x) by ring, neg_div_neg_eq]
    have hni_inv : (-(t0⁻¹))⁻¹ = -t0 :=
      inv_eq_of_mul_eq_one_right (by
        calc (-(t0⁻¹)) * (-t0) = t0⁻¹ * t0 := by ring
          _ = 1 := inv_mul_cancel₀ ht0_ne0)
    have hClosed : σ z ∈ R ∧ (σ z)⁻¹ ∈ R := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> rcases hσt with ht | ht
      · simp [ht]
      · simp [ht]
      · simp [map_inv₀, ht]
      · simp [map_inv₀, ht]
      · simp [map_neg, ht, hni]
      · simp [map_neg, ht, hni_inv]
      · simp [map_neg, map_inv₀, ht, hni_inv]
      · simp [map_neg, map_inv₀, ht, hni]
    exact ⟨fun _ => hClosed.1, fun _ => hClosed.2⟩
  · intro z hz
    have hinv_ne1 : t0⁻¹ ≠ 1 := fun h => ht0_ne1 (inv_eq_one.mp h)
    have hinv_nem1 : t0⁻¹ ≠ -1 := fun h =>
      ht0_nem1 (by simpa using congrArg Inv.inv h)
    have hnt_ne0 : -t0 ≠ 0 := neg_ne_zero.mpr ht0_ne0
    have hnt_ne1 : -t0 ≠ 1 := fun h => ht0_nem1 (by linear_combination -h)
    have hnt_nem1 : -t0 ≠ -1 := fun h => ht0_ne1 (by linear_combination -h)
    have hnti_ne0 : -(t0⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ht0_ne0)
    have hnti_ne1 : -(t0⁻¹) ≠ 1 := fun h => hinv_nem1 (by linear_combination -h)
    have hnti_nem1 : -(t0⁻¹) ≠ -1 := fun h => hinv_ne1 (by linear_combination -h)
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨ht0_ne0, ht0_ne1, ht0_nem1⟩
    · exact ⟨inv_ne_zero ht0_ne0, hinv_ne1, hinv_nem1⟩
    · exact ⟨hnt_ne0, hnt_ne1, hnt_nem1⟩
    · exact ⟨hnti_ne0, hnti_ne1, hnti_nem1⟩

/-! ## Archimedean Height Bound -/

private lemma brocard_arch {A J n : ℕ} (hA : 2 ≤ A) (hJ : J = A + 1) (h2J : 2 * J ^ 2 ≤ n !)
    {u v : ℂ} (hu : u ^ 2 = (A : ℂ)) (hv : v ^ 2 = (J : ℂ)) :
    Real.log (‖v + u‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖v - u‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      (5 / 6 : ℝ) * Real.log 2 + Real.log ((n ! : ℕ) : ℝ) / 6 := by
  have hnu : ‖u‖ ^ 2 = (A : ℝ) := by
    rw [← norm_pow, hu, Complex.norm_natCast]
  have hnv : ‖v‖ ^ 2 = (J : ℝ) := by
    rw [← norm_pow, hv, Complex.norm_natCast]
  have hprod_c : (v + u) * (v - u) = 1 := by
    calc (v + u) * (v - u) = v ^ 2 - u ^ 2 := by ring
      _ = (J : ℂ) - (A : ℂ) := by rw [hv, hu]
      _ = 1 := by rw [hJ]; push_cast; ring
  have hprod : ‖v + u‖ * ‖v - u‖ = 1 := by
    rw [← norm_mul, hprod_c, norm_one]
  have hpos_p : 0 < ‖v + u‖ := by
    by_contra hle
    have h0 : ‖v + u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at hprod
    norm_num at hprod
  have hpar := parallelogram_law_with_norm ℂ v u
  rw [hnv, hnu] at hpar
  have havg_sq : (1 / 2 * ‖v + u‖ + 1 / 2 * ‖v - u‖) ^ 2 = (J : ℝ) := by
    have hJA : (A : ℝ) = (J : ℝ) - 1 := by rw [hJ]; push_cast; ring
    linear_combination hpar / 4 + hprod / 2 + hJA / 2
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hconc := (concaveOn_rpow (p := (2 : ℝ) / 3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (v + u))) (Set.mem_Ici.mpr (norm_nonneg (v - u)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hstep1 :
      Real.log (‖v + u‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖v - u‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
        Real.log 2 + Real.log (J : ℝ) / 3 := by
    rw [show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
    have hpos_avg : 0 < 1 / 2 * ‖v + u‖ + 1 / 2 * ‖v - u‖ := by
      have := norm_nonneg (v - u)
      linarith
    calc Real.log (‖v + u‖ ^ ((2 : ℝ) / 3) + ‖v - u‖ ^ ((2 : ℝ) / 3))
        ≤ Real.log (2 * (1 / 2 * ‖v + u‖ + 1 / 2 * ‖v - u‖) ^ ((2 : ℝ) / 3)) :=
          Real.log_le_log (by positivity) (by linear_combination 2 * hconc)
      _ = Real.log 2 + ((2 : ℝ) / 3) * Real.log (1 / 2 * ‖v + u‖ + 1 / 2 * ‖v - u‖) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hpos_avg]
      _ = Real.log 2 + Real.log (J : ℝ) / 3 := by
          have hlogJ : Real.log (J : ℝ) =
              2 * Real.log (1 / 2 * ‖v + u‖ + 1 / 2 * ‖v - u‖) := by
            rw [← havg_sq, Real.log_pow, Nat.cast_ofNat]
          linarith
  have h2JR : 2 * (J : ℝ) ^ 2 ≤ ((n ! : ℕ) : ℝ) := by exact_mod_cast h2J
  have hlog2J : Real.log 2 + 2 * Real.log (J : ℝ) ≤ Real.log ((n ! : ℕ) : ℝ) := by
    have h1 : Real.log (2 * (J : ℝ) ^ 2) ≤ Real.log ((n ! : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) h2JR
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
    exact h1
  linarith

/-! ## Non-Archimedean Jet and Local Packet Estimates -/

private lemma vbound_of_sq_nat {p : ℕ} [Fact p.Prime] {z : PadicAlgCl p} {M : ℕ}
    (hz : z ^ 2 = (M : PadicAlgCl p)) : VBound p z 0 := by
  have hsq : VBound p (z ^ 2) 0 := by
    rw [hz]
    exact VBound.natCast M
  simp only [VBound, neg_zero, Real.rpow_zero, norm_pow] at hsq ⊢
  nlinarith [norm_nonneg z]

private lemma jexact_sqrt_zero (p : Nat.Primes) {M : ℕ} (hM0 : 0 < M)
    (hval0 : M.factorization p.val = 0)
    {z : PadicAlgCl p.val} (hz : z ^ 2 = (M : PadicAlgCl p.val)) :
    JExact z 0 (-(if p.val = 2 then (1 : ℝ) else 0)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hpad : padicValNat p.val M = 0 := by
    rw [← Nat.factorization_def M p.property, hval0]
  have hvM : VExact p.val (M : PadicAlgCl p.val) 0 := by
    simpa [hpad] using VExact.natCast (p := p.val) (n := M) hM0.ne'
  have hjM : JExact (z ^ 2) 0 (0 - 0) := by
    rw [hz, sub_self]
    exact (JBound.natCast M).exact hvM
  have h2 : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (if p.val = 2 then 1 else 0) :=
    VExact.prime Nat.prime_two
  simpa using hjM.of_pow h2

private lemma jexact_sqrt_pos (p : Nat.Primes) {M k : ℕ} (hM0 : 0 < M)
    (hval : M.factorization p.val = k)
    {z : PadicAlgCl p.val} (hz : z ^ 2 = (M : PadicAlgCl p.val)) :
    JExact z ((k : ℝ) / 2) (((k : ℝ) / 2) - 1 - (if p.val = 2 then 1 else 0)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hpad : padicValNat p.val M = k := by
    rw [← Nat.factorization_def M p.property, hval]
  have hjM : JExact (z ^ 2) (k : ℝ) ((k : ℝ) - 1) := by
    rw [hz, ← hpad]
    exact JExact.natCast hM0.ne'
  have h2 : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (if p.val = 2 then 1 else 0) :=
    VExact.prime Nat.prime_two
  simpa only [Nat.cast_ofNat] using hjM.of_pow h2

private lemma active_pair_of_dvd_A (p : Nat.Primes) {A J k : ℕ}
    (hA0 : 0 < A) (hJ0 : 0 < J) (hk : 1 ≤ k)
    (hfkA : A.factorization p.val = k) (hfkJ : J.factorization p.val = 0)
    {u v : PadicAlgCl p.val} (hu : u ^ 2 = (A : PadicAlgCl p.val))
    (hv : v ^ 2 = (J : PadicAlgCl p.val)) (ht : VExact p.val (v - u) 0) :
    JBound ((v + u) / (v - u) - Shape.ε true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) ∧
    JBound ((-(v + u)) / (v - u) - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let w : ℝ := if p.val = 2 then 1 else 0
  have hw0 : 0 ≤ w := by dsimp [w]; split_ifs <;> norm_num
  have hju : JExact u ((k : ℝ) / 2) ((k : ℝ) / 2 - 1 - w) :=
    jexact_sqrt_pos p hA0 hfkA hu
  have hjv : JExact v 0 (-w) :=
    jexact_sqrt_zero p hJ0 hfkJ hv
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hjvu : JExact (v - u) 0 (min (-w) ((k : ℝ) / 2 - 1 - w)) :=
    hjv.sub_of_lt hju.bound hk_pos
  have hj2 : JExact (2 : PadicAlgCl p.val) w 0 := by
    have hb := JBound.natCast (p := p.val) 2
    rw [Nat.cast_ofNat] at hb
    exact hb.exact VExact.two
  have hj2u : JExact (2 * u) (w + (k : ℝ) / 2) ((k : ℝ) / 2 - 1) :=
    (hj2.mul hju).mono (le_min (by linarith) (by linarith))
  have hdiv : JBound ((2 * u) / (v - u)) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    refine (hj2u.bound.div hjvu).mono (by linarith) ?_
    simp only [mul_zero, sub_zero, neg_zero, zero_add]
    refine le_min ?_ (by linarith)
    have hmin : (k : ℝ) / 2 - 1 ≤ w + (k : ℝ) / 2 + min (-w) ((k : ℝ) / 2 - 1 - w) := by
      rw [add_min]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact le_min (by linarith) (by linarith)
    exact hmin
  have heq0 : (v + u) / (v - u) - Shape.ε true = (2 * u) / (v - u) := by
    simp only [Shape.ε, ↓reduceIte]
    field_simp [ht.ne]
    ring
  have hb0 : JBound ((v + u) / (v - u) - Shape.ε true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    rwa [heq0]
  have heq1 : (-(v + u)) / (v - u) - Shape.ε false = -((v + u) / (v - u) - Shape.ε true) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    ring
  exact ⟨hb0, by rw [heq1]; exact hb0.neg⟩

private lemma active_pair_of_dvd_J (p : Nat.Primes) {A J k : ℕ}
    (hA0 : 0 < A) (hJ0 : 0 < J) (hk : 1 ≤ k)
    (hfkA : A.factorization p.val = 0) (hfkJ : J.factorization p.val = k)
    {u v : PadicAlgCl p.val} (hu : u ^ 2 = (A : PadicAlgCl p.val))
    (hv : v ^ 2 = (J : PadicAlgCl p.val)) (ht : VExact p.val (v - u) 0) :
    JBound ((v + u) / (v - u) - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) ∧
    JBound ((-(v + u)) / (v - u) - Shape.ε true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let w : ℝ := if p.val = 2 then 1 else 0
  have hw0 : 0 ≤ w := by dsimp [w]; split_ifs <;> norm_num
  have hju : JExact u 0 (-w) :=
    jexact_sqrt_zero p hA0 hfkA hu
  have hjv : JExact v ((k : ℝ) / 2) ((k : ℝ) / 2 - 1 - w) :=
    jexact_sqrt_pos p hJ0 hfkJ hv
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hjuv : JExact (v - u) 0 (min (-w) ((k : ℝ) / 2 - 1 - w)) := by
    have h1 : JExact (u - v) 0 (min (-w) ((k : ℝ) / 2 - 1 - w)) :=
      hju.sub_of_lt hjv.bound hk_pos
    simpa only [neg_sub] using h1.neg
  have hj2 : JExact (2 : PadicAlgCl p.val) w 0 := by
    have hb := JBound.natCast (p := p.val) 2
    rw [Nat.cast_ofNat] at hb
    exact hb.exact VExact.two
  have hj2v : JExact (2 * v) (w + (k : ℝ) / 2) ((k : ℝ) / 2 - 1) :=
    (hj2.mul hjv).mono (le_min (by linarith) (by linarith))
  have hdiv : JBound ((2 * v) / (v - u)) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    refine (hj2v.bound.div hjuv).mono (by linarith) ?_
    simp only [mul_zero, sub_zero, neg_zero, zero_add]
    refine le_min ?_ (by linarith)
    rw [add_min]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact le_min (by linarith) (by linarith)
  have heq0 : (v + u) / (v - u) - Shape.ε false = (2 * v) / (v - u) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    field_simp [ht.ne]
    ring
  have hb0 : JBound ((v + u) / (v - u) - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    rwa [heq0]
  have heq1 : (-(v + u)) / (v - u) - Shape.ε true = -((v + u) / (v - u) - Shape.ε false) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    ring
  exact ⟨hb0, by rw [heq1]; exact hb0.neg⟩

private lemma tame_pair_local (p : Nat.Primes) {z0 z1 : PadicAlgCl p.val} {k : ℕ}
    (hp3 : p.val ≠ 3) (hk1 : 1 ≤ k) (hk60 : k < 60)
    (h0 : JBound (z0 - Shape.ε true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1))
    (h1 : JBound (z1 - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)) :
    ∃ g0 g1 : ℝ,
      Shape.hex.Local p q0 z0 g0 ∧ Shape.hex.Local p q0 z1 g1 ∧
      2 * tameGain k ≤ g0 + g1 := by
  have hwild : Shape.hex.wild p.val = 0 := by
    simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 0 := by
    simp [Shape.vd, hwild]
  have hvfT : Shape.hex.vf p.val true = 0 := by
    simp [Shape.vf, hvd]
  have hvfF : Shape.hex.vf p.val false = 0 := by
    simp [Shape.vf]
  have hdepthT : Shape.hex.depth p.val true ((k : ℝ) / 2) = (k : ℝ) / 2 := by
    simp [Shape.depth, hwild, hvd, hvfT]
  have hdepthF : Shape.hex.depth p.val false ((k : ℝ) / 2) = (k : ℝ) / 2 := by
    simp [Shape.depth, hwild, hvd, hvfF]
  have hm : Shape.hex.vd p.val < (k : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild, sub_zero]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · refine ⟨-1 / 2, -1 / 2, ?_, ?_, by simp [tameGain]; norm_num⟩
    · refine Local.light true h0 hm ?_
      rw [hvfT, hdepthT]; norm_num
    · refine Local.light false h1 hm ?_
      rw [hvfF, hdepthF]; norm_num
  rcases eq_or_ne k 2 with rfl | hk_ne2
  · refine ⟨0, 0, ?_, ?_, by simp [tameGain]⟩
    · refine Local.light true h0 hm ?_
      rw [hvfT, hdepthT]; norm_num
    · refine Local.light false h1 hm ?_
      rw [hvfF, hdepthF]; norm_num
  · have hk3 : 3 ≤ k := by omega
    have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    let g0 := score q0 (Shape.hex.weightLog true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)
    let g1 := score q0 (Shape.hex.weightLog false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)
    refine ⟨g0, g1, ?_, ?_, ?_⟩
    · refine Local.active true ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) h0 hm
        (by rw [hdepthT]) (by rw [hdepthT]) (by linarith) (by linarith) ?_
      rw [hvfT, mul_zero, zero_add]
    · refine Local.active false ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) h1 hm
        (by rw [hdepthF]) (by rw [hdepthF]) (by linarith) (by linarith) ?_
      rw [hvfF, mul_zero, zero_add]
    · simp only [tameGain, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
        ↓reduceIte, g0, g1]
      linarith

private lemma large_pair_local (p : Nat.Primes) {z0 z1 : PadicAlgCl p.val} {k : ℕ}
    (hk60 : 60 ≤ k) (hk3 : p.val = 3 → 63 ≤ k)
    (h0 : JBound (z0 - Shape.ε true) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1))
    (h1 : JBound (z1 - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)) :
    ∃ g0 g1 : ℝ,
      Shape.hex.Local p q0 z0 g0 ∧ Shape.hex.Local p q0 z1 g1 ∧
      2 * (rho * (k : ℝ) - (if p.val = 3 then 1 else 0)) ≤ g0 + g1 := by
  let jT := score q0 (Shape.hex.weightLog true) 1 (29 / 30)
  let jF := score q0 (Shape.hex.weightLog false) 1 (29 / 30)
  obtain ⟨hjT0, hjF0, hrate, h3loss⟩ := scaled_rate_60_bounds
  change 0 ≤ jT at hjT0
  change 0 ≤ jF at hjF0
  change rho ≤ (jT + jF) / 4 at hrate
  change (3 * jT + jF) / 4 - 1 / 2 ≤ 1 at h3loss
  by_cases hp3 : p.val = 3
  · have hk63 : 63 ≤ k := hk3 hp3
    have hk63R : (63 : ℝ) ≤ k := by exact_mod_cast hk63
    have hwild : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3]
    have hvd : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, hwild]
    have hvfT : Shape.hex.vf p.val true = 1 / 2 := by simp [Shape.vf, hvd]
    have hvfF : Shape.hex.vf p.val false = 0 := by simp [Shape.vf]
    have hdepthT : Shape.hex.depth p.val true ((k : ℝ) / 2) = (k : ℝ) / 2 - 3 / 2 := by
      rw [Shape.depth, hwild, hvd, hvfT]; ring
    have hdepthF : Shape.hex.depth p.val false ((k : ℝ) / 2) = (k : ℝ) / 2 - 1 / 2 := by
      rw [Shape.depth, hwild, hvd, hvfF]; ring
    have hm : Shape.hex.vd p.val < (k : ℝ) / 2 - Shape.hex.wild p.val := by
      rw [hvd, hwild]; linarith
    let g0 := 1 + ((k : ℝ) / 2 - 3 / 2) * jT
    let g1 := ((k : ℝ) / 2 - 1 / 2) * jF
    refine ⟨g0, g1, ?_, ?_, ?_⟩
    · refine Local.scaled true ((k : ℝ) / 2 - 3 / 2) (29 / 30) jT h0 hm
        (by linarith) (by norm_num) (by norm_num)
        (by rw [hdepthT]) (by rw [hdepthT]; linarith) le_rfl ?_
      rw [hvfT]; dsimp [g0]; linarith
    · refine Local.scaled false ((k : ℝ) / 2 - 1 / 2) (29 / 30) jF h1 hm
        (by linarith) (by norm_num) (by norm_num)
        (by rw [hdepthF]) (by rw [hdepthF]; linarith) le_rfl ?_
      rw [hvfF]; dsimp [g1]; linarith
    · simp only [hp3, ↓reduceIte, g0, g1]
      have hmul := mul_le_mul_of_nonneg_left hrate (show (0 : ℝ) ≤ k by positivity)
      linarith
  · have hk60R : (60 : ℝ) ≤ k := by exact_mod_cast hk60
    have hwild : Shape.hex.wild p.val = 0 := by simp [Shape.wild, Shape.n, hp3]
    have hvd : Shape.hex.vd p.val = 0 := by simp [Shape.vd, hwild]
    have hvfT : Shape.hex.vf p.val true = 0 := by simp [Shape.vf, hvd]
    have hvfF : Shape.hex.vf p.val false = 0 := by simp [Shape.vf]
    have hdepthT : Shape.hex.depth p.val true ((k : ℝ) / 2) = (k : ℝ) / 2 := by
      simp [Shape.depth, hwild, hvd, hvfT]
    have hdepthF : Shape.hex.depth p.val false ((k : ℝ) / 2) = (k : ℝ) / 2 := by
      simp [Shape.depth, hwild, hvd, hvfF]
    have hm : Shape.hex.vd p.val < (k : ℝ) / 2 - Shape.hex.wild p.val := by
      rw [hvd, hwild]; linarith
    let g0 := ((k : ℝ) / 2) * jT
    let g1 := ((k : ℝ) / 2) * jF
    refine ⟨g0, g1, ?_, ?_, ?_⟩
    · refine Local.scaled true ((k : ℝ) / 2) (29 / 30) jT h0 hm
        (by linarith) (by norm_num) (by norm_num)
        (by rw [hdepthT]) (by rw [hdepthT]; linarith) le_rfl ?_
      rw [hvfT]; dsimp [g0]; linarith
    · refine Local.scaled false ((k : ℝ) / 2) (29 / 30) jF h1 hm
        (by linarith) (by norm_num) (by norm_num)
        (by rw [hdepthF]) (by rw [hdepthF]; linarith) le_rfl ?_
      rw [hvfF]; dsimp [g1]; linarith
    · simp only [hp3, ↓reduceIte, sub_zero, g0, g1]
      have hmul := mul_le_mul_of_nonneg_left hrate (show (0 : ℝ) ≤ k by positivity)
      linarith

private lemma fact_factorization_ge_div {n : ℕ} (p : Nat.Primes) :
    n / p.val ≤ (n !).factorization p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [Nat.factorization_def _ p.property]
  have hb : Nat.log p.val n < Nat.log p.val n + 2 := by omega
  rw [padicValNat_factorial hb]
  have hmem : 1 ∈ Finset.Ico 1 (Nat.log p.val n + 2) := by simp
  have hle := Finset.single_le_sum (f := fun i => n / p.val ^ i) (fun _ _ => Nat.zero_le _) hmem
  simpa only [pow_one] using hle

/-! ## Main Theorem Excluding All Brocard Solutions for `n ≥ 25000` -/

/-- No natural number `n ≥ 25000` satisfies `n ! + 1 = m ^ 2`. -/
theorem no_brocard_ge_25000 {n : ℕ} (hn : 25000 ≤ n) :
    ¬ ∃ m : ℕ, n ! + 1 = m ^ 2 := by
  rintro ⟨m, hm⟩
  have hglobal : Global Shape.Local :=
    global_of_spectral @Spectral.inequality localBridge
  obtain ⟨A, J, hA2, hJA, hcop, h4AJ, h2J, hlogAJ⟩ :=
    brocard_factor (by omega) hm
  have hA_pos : 0 < A := by omega
  have hJ_pos : 0 < J := by omega
  have hAJ_ne0 : A * J ≠ 0 := Nat.mul_ne_zero hA_pos.ne' hJ_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (A : Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (J : Qbar) (show 0 < 2 by decide)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R, hR_pos, hR_le, hmem0, hmem1, hstable, havoid⟩ :=
    brocard_envelope (by omega) hJA hx hy
  let a : Fin 2 → Qbar := ![y + x, -(y + x)]
  let b : Fin 2 → Qbar := ![y - x, y - x]
  have hab (i : Fin 2) : a i / b i ∈ R := by
    fin_cases i
    · exact hmem0
    · exact hmem1
  let g : Nat.Primes → ℝ := fun p =>
    rho * (((A * J).factorization p.val : ℕ) : ℝ) -
      step60Val n p.val - (if p.val = 3 then 1 else 0)
  let cap : Nat.Primes → ℝ := fun _ => 0
  have hgs : HasPrimeSum g
      (rho * Real.log (((A * J : ℕ) : ℝ)) - step60LogFact n - Real.log 3) :=
    (((HasPrimeSum.factorization (A * J)).const_mul rho).sub
      (hasPrimeSum_step60Val n)).sub HasPrimeSum.three
  have hcs : HasPrimeSum cap 0 := HasPrimeSum.zero
  let A_arch : ℝ := (5 / 6 : ℝ) * Real.log 2 + Real.log ((n ! : ℕ) : ℝ) / 6
  have hA_ge9 : 9 + primeSum cap ≤ A_arch := by
    rw [hcs.eq, add_zero]
    dsimp [A_arch]
    have hl : (25000 : ℝ) * Real.log 25000 - 25000 + 1 ≤ Real.log ((n ! : ℕ) : ℝ) := by
      have h1 := log_factorial_ge n (by omega)
      have hnR : (25000 : ℝ) ≤ n := by exact_mod_cast hn
      have hlogR : Real.log 25000 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
      -- `(n - 25000) * (log 25000 - 1) ≥ 0`:
      have hlog25_gt1 : (1 : ℝ) ≤ Real.log 25000 := by beal_num
      have hmono : (25000 : ℝ) * Real.log 25000 - 25000 ≤ (n : ℝ) * Real.log (n : ℝ) - n := by
        have hstepA : (n : ℝ) * Real.log 25000 ≤ (n : ℝ) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlogR (by positivity)
        have hstepB : 0 ≤ ((n : ℝ) - 25000) * (Real.log 25000 - 1) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
    have h25 : (60 : ℝ) ≤ (5 / 6 : ℝ) * Real.log 2 +
        ((25000 : ℝ) * Real.log 25000 - 25000 + 1) / 6 := by
      beal_num
    linarith
  have hbound : primeSum g ≤
      A_arch + Shape.hex.delta +
        max 0 (Real.log ((Shape.hex.n : ℝ) * R.card / 2) + budget q0) := by
    refine hglobal Shape.hex w R a b q0 A_arch g cap hw hstable havoid hab
      (by simp [q0]; norm_num) hgs.fin hcs.fin ?_ ?_ hA_ge9
    · intro i σ
      have hσx : (σ x) ^ 2 = (A : ℂ) := by rw [← map_pow, hx, map_natCast]
      have hσy : (σ y) ^ 2 = (J : ℂ) := by rw [← map_pow, hy, map_natCast]
      have harch := brocard_arch hA2 hJA h2J hσx hσy
      fin_cases i
      · dsimp [a, b]; rw [map_add, map_sub]; exact harch
      · dsimp [a, b]; rw [map_neg, map_add, map_sub, norm_neg]; exact harch
    · intro p σ
      have : Fact p.val.Prime := ⟨p.property⟩
      let u := σ x
      let v := σ y
      have hu : u ^ 2 = (A : PadicAlgCl p.val) := by
        dsimp [u]; rw [← map_pow, hx, map_natCast]
      have hv : v ^ 2 = (J : PadicAlgCl p.val) := by
        dsimp [v]; rw [← map_pow, hy, map_natCast]
      have hu0 : VBound p.val u 0 := vbound_of_sq_nat hu
      have hv0 : VBound p.val v 0 := vbound_of_sq_nat hv
      have hvp : VBound p.val (v + u) 0 := hv0.add hu0
      have hvm : VBound p.val (v - u) 0 := hv0.sub hu0
      have hprod_p : (v + u) * (v - u) = 1 := by
        calc (v + u) * (v - u) = v ^ 2 - u ^ 2 := by ring
          _ = (J : PadicAlgCl p.val) - (A : PadicAlgCl p.val) := by rw [hv, hu]
          _ = 1 := by rw [hJA]; push_cast; ring
      have hnorm_prod : ‖v + u‖ * ‖v - u‖ = 1 := by
        rw [← norm_mul, hprod_p, norm_one]
      have hvp1 : ‖v + u‖ ≤ 1 := by simpa [VBound] using hvp
      have hvm1 : ‖v - u‖ ≤ 1 := by simpa [VBound] using hvm
      have hr : VExact p.val (v + u) 0 := by
        simp only [VExact, neg_zero, Real.rpow_zero]
        nlinarith [norm_nonneg (v + u), norm_nonneg (v - u)]
      have ht : VExact p.val (v - u) 0 := by
        simp only [VExact, neg_zero, Real.rpow_zero]
        nlinarith [norm_nonneg (v + u), norm_nonneg (v - u)]
      have hpad0 (i : Fin 2) : Shape.hex.padMin (σ (a i)) (σ (b i)) = 0 := by
        fin_cases i
        · dsimp [a, b]
          rw [map_add, map_sub]
          unfold Shape.padMin
          rw [hr.padVal, ht.padVal]
          simp
        · dsimp [a, b]
          rw [map_neg, map_add, map_sub]
          unfold Shape.padMin
          rw [hr.neg.padVal, ht.padVal]
          simp
      -- Fact relating `(n !).factorization p.val` to `(A * J).factorization p.val`:
      have hfact4 : (n !).factorization p.val =
          (4 : ℕ).factorization p.val + (A * J).factorization p.val := by
        rw [← h4AJ, Nat.factorization_mul (by decide) hAJ_ne0, Finsupp.add_apply]
      have h4val : (4 : ℕ).factorization p.val = if p.val = 2 then 2 else 0 := by
        have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h4eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hp2 : p.val = 2
        · rw [hp2, Nat.Prime.factorization_self Nat.prime_two]; simp
        · have hnd : ¬ p.val ∣ 2 :=
            (Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).not.mpr hp2
          simp [hp2, Nat.factorization_eq_zero_of_not_dvd hnd]
      let k : ℕ := (A * J).factorization p.val
      have hk_ge_of_le59 (hp59 : p.val ≤ 59) : 60 ≤ k := by
        have hdiv_ge : 423 ≤ n / p.val := by
          have : 423 * p.val ≤ n := by omega
          exact (Nat.le_div_iff_mul_le p.property.pos).mpr this
        have hnf := (hdiv_ge.trans (fact_factorization_ge_div p))
        rw [hfact4, h4val] at hnf
        change 423 ≤ (if p.val = 2 then 2 else 0) + k at hnf
        split_ifs at hnf <;> omega
      have hk3_ge63 (hp3 : p.val = 3) : 63 ≤ k := by
        have hdiv_ge : 8333 ≤ n / p.val := by
          rw [hp3]; omega
        have hnf := hdiv_ge.trans (fact_factorization_ge_div p)
        have hp2 : p.val ≠ 2 := by omega
        rw [hfact4, h4val] at hnf
        simp only [hp2, ↓reduceIte, zero_add] at hnf
        exact (by omega : 63 ≤ 8333).trans hnf
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · -- `k = 0`: `p.val > 59`, so `p.val ≠ 2` and `p.val ≠ 3`:
        have hp60 : 60 ≤ p.val := by
          by_contra hlt
          have := hk_ge_of_le59 (by omega)
          omega
        have hp2 : p.val ≠ 2 := by omega
        have hp3 : p.val ≠ 3 := by omega
        have hAJ_sum : A.factorization p.val + J.factorization p.val = 0 := by
          rw [← Finsupp.add_apply, ← Nat.factorization_mul hA_pos.ne' hJ_pos.ne']
          exact hk0
        have hfA0 : A.factorization p.val = 0 := by omega
        have hfJ0 : J.factorization p.val = 0 := by omega
        have hju : JExact u 0 0 := by
          simpa [hp2] using jexact_sqrt_zero p hA_pos hfA0 hu
        have hjv : JExact v 0 0 := by
          simpa [hp2] using jexact_sqrt_zero p hJ_pos hfJ0 hv
        have hjvp : JExact (v + u) 0 (0 - 0) := by
          rw [sub_self]; exact (hjv.bound.add hju.bound).exact hr
        have hjvm : JExact (v - u) 0 (0 - 0) := by
          rw [sub_self]; exact (hjv.bound.sub hju.bound).exact ht
        have hdiv0 : JExact ((v + u) / (v - u)) 0 (0 - 0) := by
          simpa using hjvp.div_loss hjvm
        have hdiv1 : JExact ((-(v + u)) / (v - u)) 0 (0 - 0) := by
          rw [neg_div]; exact hdiv0.neg
        have hwild : Shape.hex.wild p.val = 0 := by simp [Shape.wild, Shape.n, hp3]
        have hvd : Shape.hex.vd p.val = 0 := by simp [Shape.vd, hwild]
        refine ⟨fun _ => 0, ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
        · fin_cases i
          · refine Local.inactive (m := 0) (D := 0) ?_ le_rfl (by simp [hwild, hvd])
            simpa [a, b, map_add, map_sub] using hdiv0
          · refine Local.inactive (m := 0) (D := 0) ?_ le_rfl (by simp [hwild, hvd])
            simpa [a, b, map_neg, map_add, map_sub] using hdiv1
        · dsimp [cap]; rw [hpad0 i]
        · change (A * J).factorization p.val = 0 at hk0
          simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, hpad0, add_zero, g, hk0,
            Nat.cast_zero, mul_zero, zero_sub, hp3, ↓reduceIte, sub_zero]
          have := step60Val_nonneg n p
          linarith
      · -- `1 ≤ k`: exclusively one of `A` or `J` has valuation `k`, and the other has `0`:
        have hAJ_sum : A.factorization p.val + J.factorization p.val = k := by
          rw [← Finsupp.add_apply, ← Nat.factorization_mul hA_pos.ne' hJ_pos.ne']
        have hdisj : (A.factorization p.val = k ∧ J.factorization p.val = 0) ∨
            (A.factorization p.val = 0 ∧ J.factorization p.val = k) := by
          by_cases hdA : p.val ∣ A
          · left
            have hndJ : ¬ p.val ∣ J := fun hdJ =>
              p.property.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdA hdJ)
            have hfJ0 : J.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hndJ
            exact ⟨by omega, hfJ0⟩
          · right
            have hfA0 : A.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hdA
            exact ⟨hfA0, by omega⟩
        -- Extract `z_short, z_long` corresponding to `{0, 1}` in one of the two orders:
        have hexists_d : ∃ d : Fin 2 → ℝ,
            (∀ i : Fin 2, Shape.hex.Local p q0 (σ (a i) / σ (b i)) (d i)) ∧
            2 * g p ≤ d 0 + d 1 := by
          have ha0_eq : σ (a 0) / σ (b 0) = (v + u) / (v - u) := by
            simp [a, b, u, v, map_add, map_sub]
          have ha1_eq : σ (a 1) / σ (b 1) = (-(v + u)) / (v - u) := by
            simp [a, b, u, v, map_neg, map_add, map_sub]
          by_cases hklt : k < 60
          · have hp60 : 60 ≤ p.val := by
              by_contra hlt
              have := hk_ge_of_le59 (by omega)
              omega
            have hp2 : p.val ≠ 2 := by omega
            have hp3 : p.val ≠ 3 := by omega
            have hk_eq_nf : (n !).factorization p.val = k := by
              rw [hfact4, h4val]
              simp only [hp2, ↓reduceIte, zero_add]
              rfl
            have hn_lt_sq : n < p.val ^ 2 := by
              by_contra hge
              have hsq : p.val * p.val ≤ n := by
                simpa [sq] using not_lt.mp hge
              have hp_le_div : p.val ≤ n / p.val :=
                (Nat.le_div_iff_mul_le p.property.pos).mpr hsq
              have := (hp60.trans hp_le_div).trans (fact_factorization_ge_div p)
              omega
            have hk_div : k = n / p.val := by
              rw [← hk_eq_nf]
              exact fact_factorization_eq_div_of_lt_sq p hn_lt_sq
            have hg_le_tame : g p ≤ tameGain k := by
              dsimp [g]
              change rho * (k : ℝ) - step60Val n p.val - (if p.val = 3 then 1 else 0) ≤ tameGain k
              simp only [hp3, ↓reduceIte, sub_zero]
              have h1 := tameGain_ge_of_lt_60 hklt
              have h2 := step60Q_div_le_step60Val n p
              rw [← hk_div] at h2
              linarith
            rcases hdisj with ⟨hfA, hfJ⟩ | ⟨hfA, hfJ⟩
            · obtain ⟨hb0, hb1⟩ := active_pair_of_dvd_A p hA_pos hJ_pos hk_pos hfA hfJ hu hv ht
              rw [← ha0_eq] at hb0; rw [← ha1_eq] at hb1
              obtain ⟨g0, g1, hl0, hl1, hsum⟩ := tame_pair_local p hp3 hk_pos hklt hb0 hb1
              refine ⟨![g0, g1], fun i => by fin_cases i <;> assumption, by simp; linarith⟩
            · obtain ⟨hb0, hb1⟩ := active_pair_of_dvd_J p hA_pos hJ_pos hk_pos hfA hfJ hu hv ht
              rw [← ha0_eq] at hb0; rw [← ha1_eq] at hb1
              obtain ⟨g1, g0, hl1, hl0, hsum⟩ := tame_pair_local p hp3 hk_pos hklt hb1 hb0
              refine ⟨![g0, g1], fun i => by fin_cases i <;> assumption, by simp; linarith⟩
          · have hk60 : 60 ≤ k := not_lt.mp hklt
            have hg_le_large : g p ≤ rho * (k : ℝ) - (if p.val = 3 then 1 else 0) := by
              dsimp [g]
              change rho * (k : ℝ) - step60Val n p.val - (if p.val = 3 then 1 else 0) ≤ _
              have := step60Val_nonneg n p
              linarith
            rcases hdisj with ⟨hfA, hfJ⟩ | ⟨hfA, hfJ⟩
            · obtain ⟨hb0, hb1⟩ := active_pair_of_dvd_A p hA_pos hJ_pos hk_pos hfA hfJ hu hv ht
              rw [← ha0_eq] at hb0; rw [← ha1_eq] at hb1
              obtain ⟨g0, g1, hl0, hl1, hsum⟩ := large_pair_local p hk60 hk3_ge63 hb0 hb1
              refine ⟨![g0, g1], fun i => by fin_cases i <;> assumption, by simp; linarith⟩
            · obtain ⟨hb0, hb1⟩ := active_pair_of_dvd_J p hA_pos hJ_pos hk_pos hfA hfJ hu hv ht
              rw [← ha0_eq] at hb0; rw [← ha1_eq] at hb1
              obtain ⟨g1, g0, hl1, hl0, hsum⟩ := large_pair_local p hk60 hk3_ge63 hb1 hb0
              refine ⟨![g0, g1], fun i => by fin_cases i <;> assumption, by simp; linarith⟩
        obtain ⟨d, hd_loc, hd_sum⟩ := hexists_d
        refine ⟨d, ⟨fun i => ⟨hd_loc i, ?_⟩, ?_⟩⟩
        · dsimp [cap]; rw [hpad0 i]
        · simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, hpad0, add_zero]
          exact hd_sum
  -- Compare `hbound` against `analytic_lhs_gt_rhs hn`:
  have hlogR : Real.log ((Shape.hex.n : ℝ) * R.card / 2) ≤ Real.log 6 := by
    have hR1 : (1 : ℝ) ≤ R.card := by exact_mod_cast hR_pos
    have hR4 : (R.card : ℝ) ≤ 4 := by exact_mod_cast hR_le
    rw [show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
    exact Real.log_le_log (by positivity) (by linarith)
  have hmax : max 0 (Real.log ((Shape.hex.n : ℝ) * R.card / 2) + budget q0) ≤
      max 0 (Real.log 6 + budget q0) :=
    max_le_max le_rfl (by linarith)
  rw [hgs.eq, hlogAJ] at hbound
  have hstrict := analytic_lhs_gt_rhs hn
  dsimp [A_arch] at hbound
  linarith

end JSP000328
