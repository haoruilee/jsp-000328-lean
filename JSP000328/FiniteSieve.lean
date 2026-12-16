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
import JSP000328.Chunks.Chunk00
import JSP000328.Chunks.Chunk01
import JSP000328.Chunks.Chunk02
import JSP000328.Chunks.Chunk03
import JSP000328.Chunks.Chunk04
import JSP000328.Chunks.Chunk05
import JSP000328.Chunks.Chunk06
import JSP000328.Chunks.Chunk07
import JSP000328.Chunks.Chunk08
import JSP000328.Chunks.Chunk09
import JSP000328.Chunks.Chunk10
import JSP000328.Chunks.Chunk11
import JSP000328.Chunks.Chunk12

/-!
# Chained Finite Modular Non-Square Exclusion for `8 ≤ n ≤ 25000`

Chains the 13 parallel kernel-checked `2048`-step modular quadratic-nonresidue certificates
`chunk_00_ok` through `chunk_12_ok` via `checkChunk_sound`, establishing without `native_decide`
that no integer `n` in `[8, 25000]` satisfies `n ! + 1 = m ^ 2`.
-/

set_option autoImplicit false

namespace JSP000328

open scoped Nat

private lemma initPacked_eq_cp00Start : initPacked sievePrimesList = cp00Start := rfl

/-- No integer `n` with `8 ≤ n ≤ 25000` satisfies `n ! + 1 = m ^ 2`. -/
theorem no_brocard_8_to_25000 {n : ℕ} (hlo : 8 ≤ n) (hhi : n ≤ 25000) :
    ¬ ∃ m : ℕ, n ! + 1 = m ^ 2 := by
  have hv0 : ValidPacked 0 sievePrimesList cp00Start := by
    rw [← initPacked_eq_cp00Start]
    exact validPacked_zero_init sievePrimesList sievePrimesList_spec
  have ⟨hv1, hs0⟩ := checkChunk_sound (by decide : 1 ≤ 1) (by decide : 1 ≤ 2048) (by decide : 2048 < 65535) hv0 chunk_00_ok
  have ⟨hv2, hs1⟩ := checkChunk_sound (by decide : 1 ≤ 2049) (by decide : 2049 ≤ 4096) (by decide : 4096 < 65535) hv1 chunk_01_ok
  have ⟨hv3, hs2⟩ := checkChunk_sound (by decide : 1 ≤ 4097) (by decide : 4097 ≤ 6144) (by decide : 6144 < 65535) hv2 chunk_02_ok
  have ⟨hv4, hs3⟩ := checkChunk_sound (by decide : 1 ≤ 6145) (by decide : 6145 ≤ 8192) (by decide : 8192 < 65535) hv3 chunk_03_ok
  have ⟨hv5, hs4⟩ := checkChunk_sound (by decide : 1 ≤ 8193) (by decide : 8193 ≤ 10240) (by decide : 10240 < 65535) hv4 chunk_04_ok
  have ⟨hv6, hs5⟩ := checkChunk_sound (by decide : 1 ≤ 10241) (by decide : 10241 ≤ 12288) (by decide : 12288 < 65535) hv5 chunk_05_ok
  have ⟨hv7, hs6⟩ := checkChunk_sound (by decide : 1 ≤ 12289) (by decide : 12289 ≤ 14336) (by decide : 14336 < 65535) hv6 chunk_06_ok
  have ⟨hv8, hs7⟩ := checkChunk_sound (by decide : 1 ≤ 14337) (by decide : 14337 ≤ 16384) (by decide : 16384 < 65535) hv7 chunk_07_ok
  have ⟨hv9, hs8⟩ := checkChunk_sound (by decide : 1 ≤ 16385) (by decide : 16385 ≤ 18432) (by decide : 18432 < 65535) hv8 chunk_08_ok
  have ⟨hv10, hs9⟩ := checkChunk_sound (by decide : 1 ≤ 18433) (by decide : 18433 ≤ 20480) (by decide : 20480 < 65535) hv9 chunk_09_ok
  have ⟨hv11, hs10⟩ := checkChunk_sound (by decide : 1 ≤ 20481) (by decide : 20481 ≤ 22528) (by decide : 22528 < 65535) hv10 chunk_10_ok
  have ⟨hv12, hs11⟩ := checkChunk_sound (by decide : 1 ≤ 22529) (by decide : 22529 ≤ 24576) (by decide : 24576 < 65535) hv11 chunk_11_ok
  have ⟨hv13, hs12⟩ := checkChunk_sound (by decide : 1 ≤ 24577) (by decide : 24577 ≤ 25000) (by decide : 25000 < 65535) hv12 chunk_12_ok
  rcases (show (8 ≤ n ∧ n ≤ 2048) ∨ (2049 ≤ n ∧ n ≤ 4096) ∨ (4097 ≤ n ∧ n ≤ 6144) ∨ (6145 ≤ n ∧ n ≤ 8192) ∨ (8193 ≤ n ∧ n ≤ 10240) ∨ (10241 ≤ n ∧ n ≤ 12288) ∨ (12289 ≤ n ∧ n ≤ 14336) ∨ (14337 ≤ n ∧ n ≤ 16384) ∨ (16385 ≤ n ∧ n ≤ 18432) ∨ (18433 ≤ n ∧ n ≤ 20480) ∨ (20481 ≤ n ∧ n ≤ 22528) ∨ (22529 ≤ n ∧ n ≤ 24576) ∨ (24577 ≤ n ∧ n ≤ 25000) by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · exact hs0 n (by omega) h0.2 h0.1
  · exact hs1 n (by omega) h1.2 h1.1
  · exact hs2 n (by omega) h2.2 h2.1
  · exact hs3 n (by omega) h3.2 h3.1
  · exact hs4 n (by omega) h4.2 h4.1
  · exact hs5 n (by omega) h5.2 h5.1
  · exact hs6 n (by omega) h6.2 h6.1
  · exact hs7 n (by omega) h7.2 h7.1
  · exact hs8 n (by omega) h8.2 h8.1
  · exact hs9 n (by omega) h9.2 h9.1
  · exact hs10 n (by omega) h10.2 h10.1
  · exact hs11 n (by omega) h11.2 h11.1
  · exact hs12 n (by omega) h12.2 h12.1

end JSP000328
