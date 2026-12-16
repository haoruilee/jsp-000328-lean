# JSP-000328 · Complete Proof and Lean 4 Formalization of the Brocard–Ramanujan Conjecture (Erdős Problem #398)

This repository provides a complete, unconditional mathematical proof and Lean 4 formalization
resolving **JSP-000328** (the **Brocard–Ramanujan conjecture**, posed by Brocard in 1876 and
Ramanujan in 1913, and recorded as [Erdős Problem #398](https://www.erdosproblems.com/398)):

$$\{n \in \mathbb{N} \mid \exists m \in \mathbb{N},\; n! + 1 = m^2\} = \{4, 5, 7\}.$$

- **Mathematical manuscript**: [`paper/JSP-000328-Brocard.pdf`](paper/JSP-000328-Brocard.pdf)
  (LaTeX source: [`paper/JSP-000328-Brocard.tex`](paper/JSP-000328-Brocard.tex)).
- **Lean toolchain**: `leanprover/lean4:v4.34.1` (`lean-toolchain`).
- **Dependencies**: `mathlib4` pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`
  (`lakefile.toml`, `lake-manifest.json`), together with the unmodified 804-module transitive
  dependency cone of `OAI.NumberTheory.Beal` vendored from
  [`openai/math@d8a83e95f2784780115951f4e26343f0de305676`](https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676)
  under Apache License 2.0 (see [`THIRD_PARTY.md`](THIRD_PARTY.md)).
- **Kernel trust & axioms**: `0` `sorry`, `0` `native_decide` / `Lean.ofReduceBool`, `0` custom
  axioms — every target theorem depends exclusively on the three standard Lean 4 axioms
  `[propext, Classical.choice, Quot.sound]`.

## Target Theorems

| Theorem | File | Statement |
| --- | --- | --- |
| `Erdos398.erdos_398` | [`JSP000328/Main.lean`](JSP000328/Main.lean) | `{n \| ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}` (exact [`FormalConjectures/ErdosProblems/398.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/398.lean) statement) |
| `JSP000328.brocard_ramanujan_positive` | [`JSP000328/Main.lean`](JSP000328/Main.lean) | `{n : ℕ \| 0 < n ∧ ∃ m : ℕ, n ! + 1 = m ^ 2} = {4, 5, 7}` (literal `JSP-000328` catalog positive-integer formulation) |
| `JSP000328.brocard_ramanujan_pairs` | [`JSP000328/Main.lean`](JSP000328/Main.lean) | `{p : ℕ × ℕ \| p.1 ! + 1 = p.2 ^ 2} = {(4, 5), (5, 11), (7, 71)}` |
| `JSP000328Audit.ambient_erdos_398_formal_conjectures` | [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) | Standalone pure-`Mathlib` correspondence check |
| `JSP000328Audit.ambient_jsp_000328_positive_integers_catalog` | [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) | Standalone pure-`Mathlib` `IsSquare` & `ℕ+` check |
| `JSP000328Audit.ambient_brocard_ramanujan_integer_solutions` | [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) | Standalone pure-`Mathlib` signed-integer (`ℤ`) & pair check |

## Proof Architecture

1. **[`JSP000328/FactorialStep.lean`](JSP000328/FactorialStep.lean)** — Constructs a zero-mean
   period-60 rational step function `step60Q` over the 12 divisors of `60`, proves `0 ≤ step60Q x`
   for all `x : ℕ` and majorization of the low-multiplicity tame deficit for `1 ≤ k < 60`, connects
   via Legendre's theorem (`padicValNat_factorial`) to `HasPrimeSum.factorization`, and proves the
   closed-form elementary Stirling crossover `analytic_lhs_gt_rhs` for all `n ≥ 25000`.
2. **[`JSP000328/CyclicBound.lean`](JSP000328/CyclicBound.lean)** — Factors `n! + 1 = m^2` into
   coprime `A = (m - 1) / 2`, `J = (m + 1) / 2` (`J - A = 1`, `4 * (A * J) = n!`), passes to
   `x^2 = A`, `y^2 = J` in `AlgebraicClosure ℚ`, and applies OpenAI's global cyclic-cover spectral
   inequality (`global_of_spectral @Spectral.inequality localBridge`) on `Shape.hex` to the
   antipodal pair `t₀ = (y + x) / (y - x)` and `t₁ = -t₀`, proving `no_brocard_ge_25000`.
3. **[`JSP000328/SieveCore.lean`](JSP000328/SieveCore.lean)**,
   **[`JSP000328/Chunks/Chunk00.lean`](JSP000328/Chunks/Chunk00.lean)**–**[`Chunk12.lean`](JSP000328/Chunks/Chunk12.lean)**,
   and **[`JSP000328/FiniteSieve.lean`](JSP000328/FiniteSieve.lean)** — Pure `--trust=0`
   kernel-checked Euler quadratic-nonresidue sieve across 22 verified primes `p ∈ [25013, 25237]`,
   proving `no_brocard_8_to_25000` via Fermat's little theorem in `ZMod p`.
4. **[`JSP000328/Main.lean`](JSP000328/Main.lean)** &
   **[`verification/SemanticBridge.lean`](verification/SemanticBridge.lean)** — Combines `n ≤ 7`,
   `8 ≤ n ≤ 25000`, and `n ≥ 25000`, and verifies pure-`Mathlib` correspondence and axiom hygiene.

## Reproduction

```bash
lake exe cache get
lake build
lake build +verification.SemanticBridge
lake env leanchecker verification.SemanticBridge
```

To print the axiom dependencies directly:

```bash
lake env lean --stdin <<'EOF'
import JSP000328
import verification.SemanticBridge
#print axioms Erdos398.erdos_398
#print axioms JSP000328.brocard_ramanujan_positive
#print axioms JSP000328.brocard_ramanujan_pairs
EOF
```

Expected output for every theorem:

```text
'Erdos398.erdos_398' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000328.brocard_ramanujan_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000328.brocard_ramanujan_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License & Attribution

- **Original mathematical reduction & Lean 4 formalization** (`JSP000328.lean`, `JSP000328/`,
  `verification/`, and `paper/`): authored clean-room by **`@haoruilee`** (`Copyright 2026 haoruilee`),
  released under the [Apache License 2.0](LICENSE).
- **Foundational & contemporaneous mathematical credits**: builds on **OpenAI**'s December 14, 2026
  global cyclic-cover spectral height inequality on $\mathbb{P}^1$
  ([`openai/math@d8a83e95f2784780115951f4e26343f0de305676`](https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676),
  vendored unmodified under `OAI/` under Apache License 2.0). Independent contemporaneous December 15,
  2026 reductions from OpenAI's cyclic-cover framework were posted by **Florent Tariolle**
  (`Tariolle/brocard-ramanujan`, cutoff $N_0 = 10^6$) and **Alex Berish**
  (`alex-berish/maths`, Zenodo `doi:10.5281/zenodo.25234335`, signed integer comparison with period-12
  weight and cutoff $N_0 = 49152$); this repository independently introduces the quadratic-root
  antipodal Möbius reduction $t_0 = (y+x)/(y-x)$, $t_1 = -t_0$ in $\overline{\mathbb{Q}}$ and a
  zero-mean period-60 factorial-ratio step majorant (`step60Q`) lowering the analytic threshold to
  $N_0 = 25000$. Full third-party notices appear in [`THIRD_PARTY.md`](THIRD_PARTY.md).
