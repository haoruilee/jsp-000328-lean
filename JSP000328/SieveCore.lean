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
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Kernel-Checked Modular Non-Square Sieve Core (`8 ≤ n ≤ 25000`)

Provides a pure `--trust=0` (zero `native_decide`) modular quadratic-nonresidue sieve engine using
22 odd primes `p > 25000` (`25013 .. 25237`) and proves full mathematical soundness via Fermat's
little theorem in `ZMod p` (`ZMod.pow_card_sub_one_eq_one`).
-/

set_option autoImplicit false

namespace JSP000328

open scoped Nat

/-! ## Structural Trial-Division Primality Verifier -/

/-- Returns `true` iff no `m` in `[d, min p (d + k))` divides `p`. -/
def noDivFrom : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | d, k + 1, p =>
    cond (Nat.ble p d) true
      (cond (Nat.beq (p % d) 0) false (noDivFrom (d + 1) k p))

private lemma noDivFrom_sound : ∀ {d k p : ℕ},
    noDivFrom d k p = true → ∀ m, d ≤ m → m < d + k → m < p → ¬ (m ∣ p)
  | _, 0, _, _, m, hdm, hmk, _, _ => by omega
  | d, k + 1, p, h, m, hdm, hmk, hmp, hdvd => by
    simp only [noDivFrom] at h
    cases hble : Nat.ble p d
    · rw [hble, Bool.cond_false] at h
      cases hbeq : Nat.beq (p % d) 0
      · rw [hbeq, Bool.cond_false] at h
        rcases eq_or_lt_of_le hdm with rfl | hlt
        · have hmod0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have : Nat.beq (p % d) 0 = true := Nat.beq_eq.mpr hmod0
          rw [this] at hbeq
          cases hbeq
        · exact noDivFrom_sound h m (by omega) (by omega) hmp hdvd
      · rw [hbeq] at h
        cases h
    · have hle : p ≤ d := Nat.ble_eq.mp hble
      omega

/-- Specification required of every prime modulus in `sievePrimesList`. -/
def PrimeSpec (p : ℕ) : Prop :=
  Nat.Prime p ∧ p % 2 = 1 ∧ p < 65536

/-- Decidable Boolean check sufficient for `PrimeSpec p` when `p ≤ 26000 < 162 ^ 2`. -/
def checkPrime26000 (p : ℕ) : Bool :=
  Nat.ble 3 p && Nat.beq (p % 2) 1 && Nat.ble p 26000 && noDivFrom 2 160 p

lemma checkPrime26000_sound {p : ℕ} (h : checkPrime26000 p = true) : PrimeSpec p := by
  unfold checkPrime26000 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨hp3, hodd⟩, hp26⟩, hnodiv⟩
  have hprime : Nat.Prime p := by
    by_contra hnotp
    have hmf_prime : Nat.Prime p.minFac := Nat.minFac_prime (by omega)
    have hmf_ge2 : 2 ≤ p.minFac := hmf_prime.two_le
    have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hmf_sq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnotp
    have hmf_lt162 : p.minFac < 2 + 160 := by
      by_contra hge
      have : 162 * 162 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmf_ltp : p.minFac < p := by
      by_contra hge
      have : p * p ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
      have : p * 3 ≤ p * p := Nat.mul_le_mul_left p hp3
      omega
    exact noDivFrom_sound hnodiv p.minFac hmf_ge2 hmf_lt162 hmf_ltp hmf_dvd
  exact ⟨hprime, hodd, by omega⟩

/-- The 22 odd primes `> 25000` used across all 13 sieve chunks covering `8 ≤ n ≤ 25000`. -/
def sievePrimesList : List ℕ :=
  [25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117,
   25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237]

private lemma all_checkPrime26000 : sievePrimesList.all checkPrime26000 = true := by
  decide +kernel

lemma sievePrimesList_spec : ∀ p ∈ sievePrimesList, PrimeSpec p := by
  have hall := List.all_eq_true.mp all_checkPrime26000
  exact fun p hp => checkPrime26000_sound (hall p hp)

/-! ## Binary Modular Exponentiation and Euler Quadratic-Nonresidue Obstruction -/

/-- Structural binary modular exponentiation with fuel `k` (`e < 2 ^ k`). -/
def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := modPowFuel k ((b * b) % p) (e / 2) p
    cond (Nat.beq (e % 2) 1) ((b * half) % p) half

private lemma modPowFuel_lt : ∀ (k b e : ℕ) {p : ℕ}, 1 < p → modPowFuel k b e p < p
  | 0, _, _, p, hp => Nat.mod_lt 1 (by omega)
  | k + 1, b, e, p, hp => by
    simp only [modPowFuel]
    cases Nat.beq (e % 2) 1
    · exact modPowFuel_lt k ((b * b) % p) (e / 2) hp
    · exact Nat.mod_lt _ (by omega)

private lemma modPowFuel_eq_zmod : ∀ (k b e p : ℕ), e < 2 ^ k →
    ((modPowFuel k b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e
  | 0, b, e, p, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPowFuel]
  | k + 1, b, e, p, he => by
    have he2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    have ih := modPowFuel_eq_zmod k ((b * b) % p) (e / 2) p he2
    have hbb : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) ^ 2 := by
      rw [ZMod.natCast_mod, Nat.cast_mul, sq]
    rw [hbb, ← pow_mul] at ih
    simp only [modPowFuel]
    rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with h0 | h1
    · have hbeq : Nat.beq (e % 2) 1 = false := by rw [h0]; rfl
      rw [hbeq, Bool.cond_false, ih]
      congr 1
      omega
    · have hbeq : Nat.beq (e % 2) 1 = true := by rw [h1]; rfl
      rw [hbeq, Bool.cond_true, ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_succ']
      congr 1
      omega

private lemma euler_kill_sound {p n f : ℕ} (hp : PrimeSpec p) (hf : f = n ! % p)
    (hkill : ((!(Nat.beq ((f + 1) % p) 0)) &&
      (!(Nat.beq (modPowFuel 15 ((f + 1) % p) ((p - 1) / 2) p) 1))) = true) :
    ¬ ∃ m : ℕ, n ! + 1 = m ^ 2 := by
  rcases hp with ⟨hprime, hodd, hp_lt⟩
  have : Fact p.Prime := ⟨hprime⟩
  have hp_gt2 : 2 < p := by
    have h2 := hprime.two_le
    omega
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkill
  rcases hkill with ⟨hkill1, hkill2⟩
  let r : ℕ := (f + 1) % p
  have hr_ne0 : r ≠ 0 := fun h0 => by
    have : Nat.beq r 0 = true := Nat.beq_eq.mpr h0
    rw [this] at hkill1
    cases hkill1
  have hpow_ne1 : modPowFuel 15 r ((p - 1) / 2) p ≠ 1 := fun h1 => by
    have : Nat.beq (modPowFuel 15 r ((p - 1) / 2) p) 1 = true := Nat.beq_eq.mpr h1
    rw [this] at hkill2
    cases hkill2
  have hr_eq : r = (n ! + 1) % p := by
    dsimp [r]
    rw [hf, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl p), ← Nat.add_mod]
  have hr_lt : r < p := by
    rw [hr_eq]
    exact Nat.mod_lt _ (by omega)
  rintro ⟨m, hm⟩
  let x : ZMod p := (m : ZMod p)
  have hrz : (r : ZMod p) = x ^ 2 := by
    rw [hr_eq, ZMod.natCast_mod, hm, Nat.cast_pow]
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by decide)] at hrz
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hrz
    have hle : p ≤ r := Nat.le_of_dvd (by omega) hdvd
    omega
  have he_lt : (p - 1) / 2 < 2 ^ 15 := by omega
  have hzpow : ((modPowFuel 15 r ((p - 1) / 2) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [modPowFuel_eq_zmod 15 r ((p - 1) / 2) p he_lt, hrz, ← pow_mul,
      show 2 * ((p - 1) / 2) = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx_ne0, Nat.cast_one]
  have hmod_eq : modPowFuel 15 r ((p - 1) / 2) p % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hzpow
  have hlt1 : modPowFuel 15 r ((p - 1) / 2) p < p :=
    modPowFuel_lt 15 r ((p - 1) / 2) (by omega)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod_eq
  exact hpow_ne1 hmod_eq

/-! ## Base-65536 Packed Remainder Runner and Invariant Soundness -/

/-- Specification that `packed` stores `(m ! % p)` in base `65536` for each `p ∈ ps`. -/
def ValidPacked (m : ℕ) : List ℕ → ℕ → Prop
  | [], packed => packed = 0
  | p :: ps, packed => packed % 65536 = m ! % p ∧ ValidPacked m ps (packed / 65536)

/-- Advance all base-`65536` packed remainders from `(n - 1)! % p` to `n ! % p`, and when
`testKill = true`, test whether at least one prime `p` kills `n` via Euler's criterion.
Returns `(killedBit) + 2 * newPackedRems`. -/
def stepAndTest (n : ℕ) (testKill : Bool) : List ℕ → ℕ → Bool → ℕ
  | [], _, killed => cond killed 1 0
  | p :: ps, packed, killed =>
    let f := ((packed % 65536) * n) % p
    let killed' :=
      cond killed true
        (cond testKill
          (let r := (f + 1) % p
           (!(Nat.beq r 0)) && (!(Nat.beq (modPowFuel 15 r ((p - 1) / 2) p) 1)))
          false)
    let rest := stepAndTest n testKill ps (packed / 65536) killed'
    (rest % 2) + 2 * (f + 65536 * (rest / 2))

private lemma stepAndTest_sound {n : ℕ} (hn1 : 1 ≤ n) (testKill : Bool) :
    ∀ (ps : List ℕ) (packed : ℕ) (killed : Bool),
      (∀ p ∈ ps, PrimeSpec p) →
      ValidPacked (n - 1) ps packed →
      ValidPacked n ps (stepAndTest n testKill ps packed killed / 2) ∧
      (stepAndTest n testKill ps packed killed % 2 = 1 →
        killed = true ∨ (testKill = true ∧ ¬ ∃ m : ℕ, n ! + 1 = m ^ 2))
  | [], packed, killed, _, _ => by
    simp only [stepAndTest, ValidPacked]
    cases killed <;> simp
  | p :: ps, packed, killed, hps, ⟨hhead, htail⟩ => by
    have hp : PrimeSpec p := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, PrimeSpec q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hp_lt : p < 65536 := hp.2.2
    have hp_pos : 0 < p := hp.1.pos
    let f := ((packed % 65536) * n) % p
    have hf_lt : f < 65536 := lt_trans (Nat.mod_lt _ hp_pos) hp_lt
    have hf_eq : f = n ! % p := by
      dsimp [f]
      rw [hhead, Nat.mod_mul_mod]
      have hfn : (n - 1)! * n = n ! := by
        cases hne : n with
        | zero => omega
        | succ k =>
          simp only [Nat.succ_sub_one, Nat.factorial_succ, mul_comm]
      rw [hfn]
    let killed' :=
      cond killed true
        (cond testKill
          (let r := (f + 1) % p
           (!(Nat.beq r 0)) && (!(Nat.beq (modPowFuel 15 r ((p - 1) / 2) p) 1)))
          false)
    have ⟨hval_rest, hkill_rest⟩ :=
      stepAndTest_sound hn1 testKill ps (packed / 65536) killed' hps' htail
    let rest := stepAndTest n testKill ps (packed / 65536) killed'
    change ValidPacked n ps (rest / 2) at hval_rest
    change rest % 2 = 1 → killed' = true ∨ (testKill = true ∧ ¬ ∃ m, n ! + 1 = m ^ 2) at hkill_rest
    have hout_eq : stepAndTest n testKill (p :: ps) packed killed =
        (rest % 2) + 2 * (f + 65536 * (rest / 2)) := rfl
    have hdiv2 : ((rest % 2) + 2 * (f + 65536 * (rest / 2))) / 2 = f + 65536 * (rest / 2) := by
      omega
    have hmod2 : ((rest % 2) + 2 * (f + 65536 * (rest / 2))) % 2 = rest % 2 := by
      omega
    rw [hout_eq, hdiv2, hmod2]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (f + 65536 * (rest / 2)) % 65536 = f := by omega
      rw [this, hf_eq]
    · have : (f + 65536 * (rest / 2)) / 65536 = rest / 2 := by omega
      rwa [this]
    · intro hrmod
      rcases hkill_rest hrmod with hk' | hdone
      · dsimp [killed'] at hk'
        cases killed
        · simp only [Bool.cond_false] at hk'
          cases testKill
          · simp at hk'
          · simp only [Bool.cond_true] at hk'
            exact Or.inr ⟨rfl, euler_kill_sound hp hf_eq hk'⟩
        · exact Or.inl rfl
      · exact Or.inr hdone

/-- Pack runner state `(ok, n, packedRems)` into a single `Nat`. -/
def packRun (ok : Bool) (n packedRems : ℕ) : ℕ :=
  (cond ok 1 0) + 2 * (n + 65536 * packedRems)

/-- Execute one step of the range runner over `[checkLo, hi]`. -/
def stepRunOne (checkLo hi : ℕ) (ps : List ℕ) (st : ℕ) : ℕ :=
  cond (Nat.beq (st % 2) 0) st
    (let n := (st / 2) % 65536
     cond (Nat.ble n hi)
       (let packed := (st / 2) / 65536
        let inRange := Nat.ble checkLo n
        let res := stepAndTest n inRange ps packed false
        let ok' := cond inRange (Nat.beq (res % 2) 1) true
        packRun ok' (n + 1) (res / 2))
       st)

/-- Execute `2 ^ d` steps of `stepRunOne`, forcing intermediate states to flat `Nat` literals. -/
def runTree (checkLo hi : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ
  | 0, st => stepRunOne checkLo hi ps st
  | d + 1, st =>
    let st1 := runTree checkLo hi ps d st
    cond (Nat.ble 0 st1) (runTree checkLo hi ps d st1) 0

/-- Runner invariant starting from `startN ≥ 1`. -/
private def RunInv (checkLo : ℕ) (ps : List ℕ) (startN st : ℕ) : Prop :=
  st % 2 = 1 →
    ∃ curN packed,
      curN < 65536 ∧
      st = packRun true curN packed ∧
      startN ≤ curN ∧
      ValidPacked (curN - 1) ps packed ∧
      (∀ n, startN ≤ n → n < curN → checkLo ≤ n → ¬ ∃ m : ℕ, n ! + 1 = m ^ 2)

private lemma stepRunOne_preserves {checkLo hi startN st : ℕ} {ps : List ℕ}
    (hstart : 1 ≤ startN) (hhi : hi < 65535) (hps : ∀ p ∈ ps, PrimeSpec p)
    (hinv : RunInv checkLo ps startN st) :
    RunInv checkLo ps startN (stepRunOne checkLo hi ps st) := by
  intro hout
  unfold stepRunOne at hout ⊢
  by_cases hst0 : Nat.beq (st % 2) 0 = true
  · rw [hst0, Bool.cond_true] at hout
    have : st % 2 = 0 := Nat.beq_eq.mp hst0
    omega
  · have hst0f : Nat.beq (st % 2) 0 = false := Bool.eq_false_iff.mpr hst0
    rw [hst0f, Bool.cond_false] at hout ⊢
    have hst1 : st % 2 = 1 := by
      have hne0 : st % 2 ≠ 0 := fun h0 => hst0 (Nat.beq_eq.mpr h0)
      omega
    obtain ⟨curN, packed, hcur_lt, hst_eq, hle_cur, hvalid, hnosol⟩ := hinv hst1
    have hn_decode : (st / 2) % 65536 = curN := by
      rw [hst_eq]; unfold packRun; simp only [Bool.cond_true]; omega
    have hp_decode : (st / 2) / 65536 = packed := by
      rw [hst_eq]; unfold packRun; simp only [Bool.cond_true]; omega
    dsimp only at hout ⊢
    rw [hn_decode] at hout ⊢
    by_cases hble : Nat.ble curN hi = true
    · rw [hble, Bool.cond_true, hp_decode] at hout ⊢
      have hcur_le_hi : curN ≤ hi := Nat.ble_eq.mp hble
      have hcur1 : 1 ≤ curN := le_trans hstart hle_cur
      let inRange := Nat.ble checkLo curN
      let res := stepAndTest curN inRange ps packed false
      have ⟨hvalid_next, hkill_next⟩ :=
        stepAndTest_sound hcur1 inRange ps packed false hps hvalid
      change ValidPacked curN ps (res / 2) at hvalid_next
      let ok' := cond inRange (Nat.beq (res % 2) 1) true
      have hok'_true : ok' = true := by
        change packRun ok' (curN + 1) (res / 2) % 2 = 1 at hout
        unfold packRun at hout
        by_cases hok : ok' = true
        · exact hok
        · have hokf : ok' = false := Bool.eq_false_iff.mpr hok
          rw [hokf, Bool.cond_false] at hout
          omega
      refine ⟨curN + 1, res / 2, by omega, ?_, by omega, by simpa using hvalid_next, ?_⟩
      · change packRun ok' (curN + 1) (res / 2) = packRun true (curN + 1) (res / 2)
        rw [hok'_true]
      · intro n hsn hncur hchk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hncur) with hlt | rfl
        · exact hnosol n hsn hlt hchk
        · have hin : inRange = true := Nat.ble_eq.mpr hchk
          have hres1 : res % 2 = 1 := by
            dsimp [ok'] at hok'_true
            rw [hin, Bool.cond_true] at hok'_true
            exact Nat.beq_eq.mp hok'_true
          rcases hkill_next hres1 with hfalse | ⟨_, hkill⟩
          · cases hfalse
          · exact hkill
    · have hblef : Nat.ble curN hi = false := Bool.eq_false_iff.mpr hble
      rw [hblef, Bool.cond_false] at hout ⊢
      exact ⟨curN, packed, hcur_lt, hst_eq, hle_cur, hvalid, hnosol⟩

private lemma runTree_preserves {checkLo hi startN : ℕ} {ps : List ℕ}
    (hstart : 1 ≤ startN) (hhi : hi < 65535) (hps : ∀ p ∈ ps, PrimeSpec p) :
    ∀ (d st : ℕ), RunInv checkLo ps startN st →
      RunInv checkLo ps startN (runTree checkLo hi ps d st)
  | 0, st, hinv => stepRunOne_preserves hstart hhi hps hinv
  | d + 1, st, hinv => by
    simp only [runTree]
    have h1 := runTree_preserves hstart hhi hps d st hinv
    have hble : Nat.ble 0 (runTree checkLo hi ps d st) = true :=
      Nat.ble_eq.mpr (Nat.zero_le _)
    rw [hble, Bool.cond_true]
    exact runTree_preserves hstart hhi hps d _ h1

/-- Boolean chunk verifier executing `2 ^ 11 = 2048` steps over `[lo, hi]`. -/
def checkChunk (lo checkLo hi startPack endPack : ℕ) : Bool :=
  Nat.beq (runTree checkLo hi sievePrimesList 11 (packRun true lo startPack))
          (packRun true (hi + 1) endPack)

/-- Master soundness theorem for a single `checkChunk` certificate. -/
theorem checkChunk_sound {lo checkLo hi startPack endPack : ℕ}
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi < 65535)
    (hstart : ValidPacked (lo - 1) sievePrimesList startPack)
    (hcert : checkChunk lo checkLo hi startPack endPack = true) :
    ValidPacked hi sievePrimesList endPack ∧
    (∀ n, lo ≤ n → n ≤ hi → checkLo ≤ n → ¬ ∃ m : ℕ, n ! + 1 = m ^ 2) := by
  have heq : runTree checkLo hi sievePrimesList 11 (packRun true lo startPack) =
      packRun true (hi + 1) endPack :=
    Nat.beq_eq.mp hcert
  have hinit : RunInv checkLo sievePrimesList lo (packRun true lo startPack) := by
    intro _
    refine ⟨lo, startPack, by omega, rfl, le_rfl, hstart, ?_⟩
    intro n h1 h2
    omega
  have hend := runTree_preserves hlo hhi sievePrimesList_spec 11 _ hinit
  rw [heq] at hend
  have hmod1 : packRun true (hi + 1) endPack % 2 = 1 := by
    unfold packRun; simp only [Bool.cond_true]; omega
  obtain ⟨curN, packed, hcur_lt, hpack_eq, _, hvalid_end, hnosol_end⟩ := hend hmod1
  have hhi1_lt : hi + 1 < 65536 := by omega
  have hcur_eq : curN = hi + 1 := by
    have hdiv := congrArg (fun x => (x / 2) % 65536) hpack_eq
    unfold packRun at hdiv
    simp only [Bool.cond_true] at hdiv
    omega
  have hpacked_eq : packed = endPack := by
    have hdiv := congrArg (fun x => (x / 2) / 65536) hpack_eq
    unfold packRun at hdiv
    simp only [Bool.cond_true] at hdiv
    omega
  subst hcur_eq hpacked_eq
  exact ⟨by simpa using hvalid_end, fun n h1 h2 h3 => hnosol_end n h1 (by omega) h3⟩

/-- Initial packed vector of `0! % p = 1` across `ps`. -/
def initPacked : List ℕ → ℕ
  | [] => 0
  | _ :: ps => 1 + 65536 * initPacked ps

lemma validPacked_zero_init : ∀ (ps : List ℕ), (∀ p ∈ ps, PrimeSpec p) →
    ValidPacked 0 ps (initPacked ps)
  | [], _ => rfl
  | p :: ps, hps => by
    have hp := hps p (List.mem_cons_self ..)
    have hp1 : 1 < p := hp.1.one_lt
    simp only [ValidPacked, initPacked, Nat.factorial_zero]
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_eq_of_lt hp1]; omega
    · have : (1 + 65536 * initPacked ps) / 65536 = initPacked ps := by omega
      rw [this]
      exact validPacked_zero_init ps (fun q hq => hps q (List.mem_cons_of_mem p hq))

end JSP000328
