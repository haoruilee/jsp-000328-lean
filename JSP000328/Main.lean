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
import JSP000328.FiniteSieve
import JSP000328.CyclicBound

/-!
# Complete Resolution of the Brocard–Ramanujan Conjecture (`JSP-000328` · Erdős Problem #398)

Combines:
1. Direct small-integer analysis for `0 ≤ n ≤ 7` (`4! + 1 = 5^2`, `5! + 1 = 11^2`, `7! + 1 = 71^2`,
   and no solutions for `n ∈ {0, 1, 2, 3, 6}`),
2. Pure `--trust=0` kernel-checked modular quadratic-nonresidue exclusion for `8 ≤ n ≤ 25000`
   (`JSP000328.no_brocard_8_to_25000`), and
3. The symmetric degree-six cyclic-cover spectral height exclusion for `n ≥ 25000`
   (`JSP000328.no_brocard_ge_25000`),

establishing both the exact `FormalConjectures` formulation
`Erdos398.erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}` and the positive-integer and
ordered-pair classifications.
-/

set_option autoImplicit false

namespace JSP000328

open scoped Nat

private lemma not_sq_2 : ¬ ∃ m : ℕ, 2 = m ^ 2 := by
  rintro ⟨m, hm⟩
  have hlt : m < 2 := by nlinarith
  interval_cases m <;> omega

private lemma not_sq_3 : ¬ ∃ m : ℕ, 3 = m ^ 2 := by
  rintro ⟨m, hm⟩
  have hlt : m < 2 := by nlinarith
  interval_cases m <;> omega

private lemma not_sq_7 : ¬ ∃ m : ℕ, 7 = m ^ 2 := by
  rintro ⟨m, hm⟩
  have hlt : m < 3 := by nlinarith
  interval_cases m <;> omega

private lemma not_sq_721 : ¬ ∃ m : ℕ, 721 = m ^ 2 := by
  rintro ⟨m, hm⟩
  have hlt : m < 27 := by nlinarith
  interval_cases m <;> omega

/-- Exact equivalence for all natural numbers `n`: `n ! + 1` is a square iff `n ∈ {4, 5, 7}`. -/
theorem brocard_iff (n : ℕ) :
    (∃ m : ℕ, n ! + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  constructor
  · intro h
    by_cases hn7 : n ≤ 7
    · interval_cases n
      · exfalso; exact not_sq_2 (by simpa [Nat.factorial] using h)
      · exfalso; exact not_sq_2 (by simpa [Nat.factorial] using h)
      · exfalso; exact not_sq_3 (by simpa [Nat.factorial] using h)
      · exfalso; exact not_sq_7 (by simpa [Nat.factorial] using h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact not_sq_721 (by simpa [Nat.factorial] using h)
      · exact Or.inr (Or.inr rfl)
    · exfalso
      by_cases hn25 : n ≤ 25000
      · exact no_brocard_8_to_25000 (by omega) hn25 h
      · exact no_brocard_ge_25000 (by omega) h
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

/-- Literal `JSP-000328` catalog positive-integer formulation:
*"Are 4, 5, and 7 the only positive integers whose factorial plus one is a square?"* -/
theorem brocard_ramanujan_positive :
    {n : ℕ | 0 < n ∧ ∃ m : ℕ, n ! + 1 = m ^ 2} = {4, 5, 7} := by
  ext n
  change (0 < n ∧ ∃ m : ℕ, n ! + 1 = m ^ 2) ↔ n ∈ ({4, 5, 7} : Set ℕ)
  rw [brocard_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Complete classification of all natural-number solution pairs `(n, m)` to `n ! + 1 = m ^ 2`. -/
theorem brocard_ramanujan_pairs :
    {p : ℕ × ℕ | p.1 ! + 1 = p.2 ^ 2} = {(4, 5), (5, 11), (7, 71)} := by
  ext ⟨n, m⟩
  change n ! + 1 = m ^ 2 ↔ (n, m) ∈ ({(4, 5), (5, 11), (7, 71)} : Set (ℕ × ℕ))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hm
    rcases (brocard_iff n).mp ⟨m, hm⟩ with rfl | rfl | rfl
    · have h25 : 25 = m ^ 2 := by simpa [Nat.factorial] using hm
      have : m = 5 := by nlinarith
      exact Or.inl ⟨rfl, this⟩
    · have h121 : 121 = m ^ 2 := by simpa [Nat.factorial] using hm
      have : m = 11 := by nlinarith
      exact Or.inr (Or.inl ⟨rfl, this⟩)
    · have h5041 : 5041 = m ^ 2 := by simpa [Nat.factorial] using hm
      have : m = 71 := by nlinarith
      exact Or.inr (Or.inr ⟨rfl, this⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end JSP000328

namespace Erdos398

open Nat

/-- **Brocard's Problem (Erdős Problem #398 / JSP-000328)**:
`n ! + 1 = m ^ 2` has natural-number solutions exclusively for `n ∈ {4, 5, 7}`
(matching `FormalConjectures/ErdosProblems/398.lean`). -/
theorem erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7} := by
  ext n
  change (∃ m : ℕ, n ! + 1 = m ^ 2) ↔ n ∈ ({4, 5, 7} : Set ℕ)
  rw [JSP000328.brocard_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

end Erdos398
