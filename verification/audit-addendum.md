# Supplemental Forensic Verification Addendum — JSP-000328 (Commit `0f2fb9dc9dbb`)

This post-Commit-A addendum records additional independent mechanical, numerical, and provenance checks performed on immutable Proof Commit A **`0f2fb9dc9dbbc6e9483e27799e08f813271b4921`** (`v1.0.0-proof`). No proof file, library file, manuscript file, bridge file, toolchain pin, or manifest was modified.

## 1. Full 20/20 Authored-File `--trust=0` & 19/19 Leaf-Module `leanchecker` Coverage

- **Zero-trust strict kernel check (`lake env lean --trust=0 -DwarningAsError=true`)**: **20/20 PASS** (exit code `0`, `0` warnings) across `JSP000328.lean`, `JSP000328/FactorialStep.lean`, `JSP000328/CyclicBound.lean`, `JSP000328/SieveCore.lean`, `JSP000328/FiniteSieve.lean`, `JSP000328/Main.lean`, `verification/SemanticBridge.lean`, and `JSP000328/Chunks/Chunk00.lean`–`Chunk12.lean`.
- **Independent kernel replay (`lake env leanchecker`)**: **19/19 PASS** (exit code `0`) across all 13 sieve chunks (`JSP000328.Chunks.Chunk00`–`Chunk12`), `JSP000328.FactorialStep` (`4.35s`, `2.80 GB` peak RSS), `JSP000328.CyclicBound` (`2.70s`, `4.05 GB`), `JSP000328.SieveCore` (`2.25s`, `2.14 GB`), `JSP000328.FiniteSieve` (`1.94s`, `2.11 GB`), `JSP000328.Main` (`2.41s`, `4.03 GB`), and `verification.SemanticBridge` (`2.29s`, `4.02 GB`).
- **Transitive axiom audit (`#print axioms`)**: All 9 target and bridge declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`:
  - `Erdos398.erdos_398`
  - `JSP000328.brocard_ramanujan_positive`
  - `JSP000328.brocard_ramanujan_pairs`
  - `JSP000328.brocard_iff`
  - `JSP000328.no_brocard_ge_25000`
  - `JSP000328.no_brocard_8_to_25000`
  - `JSP000328Audit.ambient_erdos_398_formal_conjectures`
  - `JSP000328Audit.ambient_jsp_000328_positive_integers_catalog`
  - `JSP000328Audit.ambient_brocard_ramanujan_integer_solutions`
- **Soundness scan across `JSP000328/`, `JSP000328.lean`, `verification/SemanticBridge.lean`, and all 804 files in `OAI/`**: Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `@[implemented_by]`, `@[extern]`, or `unsafe` declarations. The three `private partial def` helpers in `OAI/NumberTheory/Transcendence/Tensor/Diagonal/Bound.lean` (`num?`, `derive`, `deriveCore`) are `MetaM` elaboration tactics (`diag_bound`) and never enter any kernel proof term or axiom set.
- **Unmodified upstream library slice**: `OAI/` contains 804 `.lean` files from `openai/math@d8a83e95f2784780115951f4e26343f0de305676` (`Apache-2.0`), of which 803 are transitively imported by `JSP000328` (533 under `OAI.NumberTheory.Beal`). No upstream `OAI/` file was patched or ported.

## 2. Independent Numerical Re-Verification of `paper/JSP-000328-Brocard.tex`

All rational weights and numerical inequalities in `paper/JSP-000328-Brocard.tex` (and `JSP000328/FactorialStep.lean`) were independently recomputed using exact Python `fractions.Fraction` and `math` arithmetic:

| Quantity | Verified Value | Paper Claim |
| --- | --- | --- |
| $\sum_{d \in D_{60}} c_d / d$ | `0` (exact rational) | `0` |
| Scaled slope at $q = 7/2, d_0 = 29/30$ | `0.234859...` | `0.234859... > 0.2347` |
| $\min_{0 \le x < 60} \psi_{60}(x)$ | `0` (exact rational) | `≥ 0` |
| $\min_{1 \le k \le 59} (\psi_{60}(k) - (\rho k - G_{\mathrm{tame}}(k)))$ | `+0.001505` (at $k = 40$) | `≥ 0` |
| $\rho - 1/6$ | `2041 / 30000` (`0.068033...`) | `2041 / 30000` |
| $\mathrm{budget}(3.5)$ / $\log 6 + \mathrm{budget}(3.5)$ | `-0.649319` / `+1.142440` | matches |
| Combined RHS constant | `3.693345` | `< 4.8` |
| Exact LHS vs. RHS constant at $n = 25000$ | `66.744` vs. `3.693` (margin `+63.050`) | `> 4.8` |

## 3. Minor Bibliographic Note & Metadata Checks

- **`formalization.yaml`**: Validated with `yaml.safe_load` (`version: v0.4`, zero parse errors or `#` comment truncation).
- **Commit-A SHA-256 hashes**: All 11/11 hashes listed in `verification/lean-verify-report.md` match the files at Commit A `0f2fb9dc9dbbc6e9483e27799e08f813271b4921` verbatim.
- **Bibliographic erratum (`Brocard1885`, non-mathematical)**: In `paper/JSP-000328-Brocard.tex` (line 255, untouched in Commit A), `\bibitem{Brocard1885}` cites *L'Intermédiaire des Mathématiciens* **6** (1899), 101; **12** (1905), 100 (following the 1885 AFAS query), whereas the catalog PR summary cites *Question 1532*, *Nouvelles Annales de Mathématiques (3)* **4** (1885), 391 (the standard secondary reference for Brocard's 1885 restatement).

## 4. Public Server-Side Priority Timeline (UTC)

For full reviewer transparency (cf. `docs/award-process.md`, where earliest verifiable public completion of a complete proof commit—not PR opening time—governs priority):

| Timestamp (UTC) | Event |
| --- | --- |
| `2026-12-15T07:46:08Z` | `openai/math` PR `#9` (`d8a83e95f2784780115951f4e26343f0de305676`) merges, publishing the global cyclic-cover spectral height inequality and `OAI.NumberTheory.Beal.*`. |
| `2026-12-15T10:39:45Z` | `Tariolle/brocard-ramanujan` created public (`PublicEvent`). |
| `2026-12-15T11:08:38Z` | `Tariolle/brocard-ramanujan` pushes complete Lean 4.34.1 proof commit `15f52f31b3aa42d7d742f93b5c2e710e75a14769` (`N_0 = 10^6`). |
| `2026-12-15T11:25:21Z` | Alex Berish creates Zenodo record `10.5281/zenodo.25234335` (`alex-berish/maths`, commit `0e0f23c6a7`, `N_0 = 49152`). |
| `2026-12-15T12:46:42Z` | GitHub-signed PR `#1` merge commit `8d8d4730f2c46d6e84e9735c3c5e1bc4341fbf8a` on `Tariolle/brocard-ramanujan`. |
| `2026-12-15T16:44:13Z` | Palomar Registry CI run `49589305452` succeeds on `Tariolle/brocard-ramanujan@06482623` (Lean v4.36.0 port modifying 43 upstream `OAI/` files; later recorded as `PALOMAR-2026-12-18-000178`). |
| `2026-12-16T01:37:02Z` | `haoruilee/jsp-000328-lean` created public with immutable Proof Commit A `0f2fb9dc9dbbc6e9483e27799e08f813271b4921` (antipodal quadratic-root reduction, period-60 majorant, `N_0 = 25000`, 804 unmodified `OAI/` files, Lean v4.34.1). |
| `2026-12-16T01:39:42Z` | `TheJustinSunPrize/awards` PR `#5840` opened by `@haoruilee`. |
| `2026-12-16T21:58:16Z` | `TheJustinSunPrize/awards` PR `#5845` opened by `@Tariolle` (companion preprint `arXiv:2612.26449` submitted `2026-12-16`). |
| `2026-12-18T05:49:00Z` | Release `v1.0.0-proof` published on `haoruilee/jsp-000328-lean` anchoring Commit A `0f2fb9dc9dbb`. |
| `2026-12-18T06:05:13Z` | Initial GitHub Actions CI run `50235194445` completes green on Commit A. |

*This addendum accompanies the upgraded 20-file `--trust=0` + 19-module `leanchecker` + 9-declaration `#print axioms` workflow in `.github/workflows/verify-commit-a.yml`.*
