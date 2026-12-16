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
import JSP000328

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000328 (Erdős Problem #398 / Brocard–Ramanujan)

Verifies without modifying any proof file that the main results of `JSP000328` imply textbook
**pure-`Mathlib` statements** whose theorem signatures refer to **zero** `JSP000328`, `Erdos398`,
or `OAI` definitions:

1. **`ambient_erdos_398_formal_conjectures`**: exact `FormalConjectures/ErdosProblems/398.lean`
   statement `{n : ℕ | ∃ m : ℕ, Nat.factorial n + 1 = m ^ 2} = {4, 5, 7}`.
2. **`ambient_jsp_000328_positive_integers_catalog`**: literal `JSP-000328` catalog question
   (*"Are 4, 5, and 7 the only positive integers whose factorial plus one is a square?"*) using
   `PNat` (`ℕ+`) as well as `{n : ℕ | 0 < n ∧ IsSquare (Nat.factorial n + 1)} = {4, 5, 7}`.
3. **`ambient_brocard_ramanujan_integer_solutions`**: two-sided integer (`ℤ`) square formulation
   `{n : ℕ | ∃ z : ℤ, (Nat.factorial n : ℤ) + 1 = z ^ 2} = {4, 5, 7}` and complete natural-pair
   classification `{(n, m) : ℕ × ℕ | Nat.factorial n + 1 = m ^ 2} = {(4, 5), (5, 11), (7, 71)}`.
-/

namespace JSP000328Audit

/-- **Exact `FormalConjectures` Formulation of Erdős Problem #398**
(using zero `JSP000328`, `Erdos398`, or `OAI` definitions in its signature). -/
theorem ambient_erdos_398_formal_conjectures :
    {n : ℕ | ∃ m : ℕ, Nat.factorial n + 1 = m ^ 2} = {4, 5, 7} :=
  Erdos398.erdos_398

/-- **Literal `JSP-000328` Catalog Positive-Integer and `IsSquare` Formulation**:
*"Are 4, 5, and 7 the only positive integers whose factorial plus one is a square?"* -/
theorem ambient_jsp_000328_positive_integers_catalog :
    ({n : ℕ | 0 < n ∧ IsSquare (Nat.factorial n + 1)} = {4, 5, 7}) ∧
    (∀ n : ℕ+, IsSquare (Nat.factorial (n : ℕ) + 1) ↔
      (n : ℕ) = 4 ∨ (n : ℕ) = 5 ∨ (n : ℕ) = 7) := by
  have hsq (k : ℕ) : IsSquare k ↔ ∃ m : ℕ, k = m ^ 2 := by
    simp only [IsSquare, sq]
  refine ⟨?_, ?_⟩
  · ext n
    change (0 < n ∧ IsSquare (Nat.factorial n + 1)) ↔ n ∈ ({4, 5, 7} : Set ℕ)
    rw [hsq, ← JSP000328.brocard_ramanujan_positive]
    rfl
  · intro n
    rw [hsq]
    exact JSP000328.brocard_iff (n : ℕ)

/-- **Signed-Integer (`ℤ`) Square and Complete `(n, m)` Solution-Pair Classification**. -/
theorem ambient_brocard_ramanujan_integer_solutions :
    ({n : ℕ | ∃ z : ℤ, (Nat.factorial n : ℤ) + 1 = z ^ 2} = {4, 5, 7}) ∧
    ({p : ℕ × ℕ | Nat.factorial p.1 + 1 = p.2 ^ 2} = {(4, 5), (5, 11), (7, 71)}) := by
  refine ⟨?_, JSP000328.brocard_ramanujan_pairs⟩
  ext n
  change (∃ z : ℤ, (Nat.factorial n : ℤ) + 1 = z ^ 2) ↔ n ∈ ({4, 5, 7} : Set ℕ)
  rw [← Erdos398.erdos_398]
  change (∃ z : ℤ, (Nat.factorial n : ℤ) + 1 = z ^ 2) ↔
    (∃ m : ℕ, Nat.factorial n + 1 = m ^ 2)
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.natAbs, ?_⟩
    have hcast : ((Nat.factorial n + 1 : ℕ) : ℤ) = ((z.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, hz]
    exact Int.ofNat.inj hcast
  · rintro ⟨m, hm⟩
    refine ⟨(m : ℤ), ?_⟩
    exact_mod_cast hm

/-- info: 'Erdos398.erdos_398' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos398.erdos_398

/-- info: 'JSP000328.brocard_ramanujan_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000328.brocard_ramanujan_positive

/-- info: 'JSP000328.brocard_ramanujan_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000328.brocard_ramanujan_pairs

/-- info: 'JSP000328Audit.ambient_erdos_398_formal_conjectures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_398_formal_conjectures

/-- info: 'JSP000328Audit.ambient_jsp_000328_positive_integers_catalog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_jsp_000328_positive_integers_catalog

/-- info: 'JSP000328Audit.ambient_brocard_ramanujan_integer_solutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_brocard_ramanujan_integer_solutions

end JSP000328Audit
