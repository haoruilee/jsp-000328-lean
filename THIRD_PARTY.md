# Third-Party Notices and Attribution

This repository contains an original, clean-room mathematical proof and Lean 4 formalization of
**JSP-000328** (the **Brocard–Ramanujan conjecture**, recorded as
[Erdős Problem #398](https://www.erdosproblems.com/398): the Diophantine equation $n! + 1 = m^2$
in natural numbers has solutions exclusively for $n \in \{4, 5, 7\}$).

## Upstream Lean Libraries & Modules

1. **`openai/math` (`OAI`)** — unmodified vendored transitive dependency cone (804 `.lean` modules
   under `OAI/`, byte-identical to upstream paths `lean/OAI/**/*.lean`):
   - Root entrypoints imported by `JSP000328`:
     - `OAI/NumberTheory/Beal/SpectralBound/Inequality.lean` (upstream: `lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean`)
     - `OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean` (upstream: `lean/OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean`)
     - `OAI/NumberTheory/Beal/Cyclic/Bridge.lean` (upstream: `lean/OAI/NumberTheory/Beal/Cyclic/Bridge.lean`)
     - `OAI/NumberTheory/Beal/PrimitiveSum.lean` (upstream: `lean/OAI/NumberTheory/Beal/PrimitiveSum.lean`)
     - `OAI/NumberTheory/Beal/Cyclic/PrimeSum.lean` (upstream: `lean/OAI/NumberTheory/Beal/Cyclic/PrimeSum.lean`)
     - `OAI/NumberTheory/Beal/Cyclic/Score.lean` (upstream: `lean/OAI/NumberTheory/Beal/Cyclic/Score.lean`)
     - `OAI/NumberTheory/Beal/Cyclic/Shape.lean` (upstream: `lean/OAI/NumberTheory/Beal/Cyclic/Shape.lean`)
     - `OAI/NumberTheory/Beal/Jets/Peel.lean` (upstream: `lean/OAI/NumberTheory/Beal/Jets/Peel.lean`)
     - `OAI/NumberTheory/Beal/Numerics.lean` (upstream: `lean/OAI/NumberTheory/Beal/Numerics.lean`)
   - URL: https://github.com/openai/math
   - Commit: `d8a83e95f2784780115951f4e26343f0de305676`
   - License: Apache License 2.0 (Copyright OpenAI)
   - Used for the global cyclic-cover spectral height inequality
     `OAI.NumberTheory.Beal.Cyclic.global_of_spectral` instantiated with
     `OAI.NumberTheory.Beal.Spectral.inequality` and
     `OAI.NumberTheory.Beal.Cyclic.localBridge`, $p$-adic jet algebra (`JBound`, `JExact`), and
     kernel-checked rational interval arithmetic (`beal_num`).

2. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`)
   - License: Apache License 2.0
   - Used for prime factorizations of factorials, finite-field arithmetic (`ZMod p` and Fermat's
     little theorem), algebraic closures (`AlgebraicClosure ℚ`, `PadicAlgCl p`), complex norms,
     concavity, and real logarithms.

3. **`google-deepmind/formal-conjectures`** (statement correspondence reference; not imported as a
   build dependency)
   - URL: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/398.lean
   - License: Apache License 2.0 (Copyright 2025 The Formal Conjectures Authors)
   - Reference formal statement:
     `theorem erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}`.

## Mathematical Sources Credited

- **Henri Brocard**, *Question 166*, Nouvelle Correspondance Mathématique **2** (1876), 287; and
  *Question 1532*, L'Intermédiaire des Mathématiciens **6** (1899), 101; **12** (1905), 100
  (following Brocard's 1885 AFAS query).
- **Srinivasa Ramanujan**, *Question 469*, Journal of the Indian Mathematical Society **5** (1913),
  59; reprinted in *Collected Papers of Srinivasa Ramanujan*, Cambridge University Press, 1927,
  p. 327.
- **Paul Erdős and Ronald L. Graham**, *Old and New Problems and Results in Combinatorial Number
  Theory*, Monographies de L'Enseignement Mathématique **28**, Université de Genève, 1980, p. 77
  (`[ErGr80, p. 77]`), recorded as Problem #398 at
  [erdosproblems.com/398](https://www.erdosproblems.com/398).
- **Marius Overholt**, *The diophantine equation $n! + 1 = m^2$*, Bulletin of the London
  Mathematical Society **25** (1993), no. 2, 104 (`[Ov93]`).
- **Bruce C. Berndt and William F. Galway**, *On the Brocard–Ramanujan Diophantine equation
  $n! + 1 = m^2$*, The Ramanujan Journal **4** (2000), 41–42.
- **OpenAI**, *Absolute spectral height inequalities on the projective line* and *Beal's conjecture
  and primes of order three*, December 14, 2026
  (`https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints`,
  Apache License 2.0), supplying the global cyclic-cover spectral height inequality on $\mathbb{P}^1$
  upon which the symmetric degree-six cyclic-cover reduction in `paper/JSP-000328-Brocard.pdf` and
  `JSP000328/` builds.
- **Contemporaneous independent December 15, 2026 reductions** from OpenAI's December 14, 2026
  cyclic-cover bound (not imported or copied; noted for scholarly attribution):
  - **Florent Tariolle**, `https://github.com/Tariolle/brocard-ramanujan` (December 15, 2026;
    direct signed-integer comparison with cutoff $N_0 = 10^6$).
  - **Alex Berish**, *A Lean 4 proof of the Brocard–Ramanujan problem (Erdős 398)*,
    `https://github.com/alex-berish/maths/tree/main/brocard-ramanujan`, Zenodo
    `https://doi.org/10.5281/zenodo.25234335` (December 15, 2026; signed-integer comparison with
    period-12 von Mangoldt weight and cutoff $N_0 = 49152$).
