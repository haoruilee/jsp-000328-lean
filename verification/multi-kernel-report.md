# Independent 3-Kernel Verification Report — JSP-000328 (Exact Commit `0f2fb9dc9dbb`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`0f2fb9dc9dbbc6e9483e27799e08f813271b4921`, release `v1.0.0-proof`, Lean `v4.34.1`, all 804 upstream `OAI/` files unmodified) without porting to a newer Lean version.

The full transitive environment of `verification.SemanticBridge` and all 9 target/bridge declarations was exported using `leanprover/lean4export` (`v4.34.0`, commit `076e8e57707e813375e8f9da8bf989799ace9680`, compiled directly against `leanprover/lean4:v4.34.1`) in format `3.1.0`, and independently verified by two external Rust Lean 4 kernels in addition to Lean `v4.34.1`'s own `--trust=0` kernel and `leanchecker`.

## Summary

- **Proof Commit A**: `0f2fb9dc9dbbc6e9483e27799e08f813271b4921` (`v1.0.0-proof`)
- **Exporter**: `leanprover/lean4export` `v4.34.0` (`076e8e57707e813375e8f9da8bf989799ace9680`) built on `leanprover/lean4:v4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`)
- **Export format**: `3.1.0` NDJSON (`verification.SemanticBridge`, 9/9 target and bridge declarations confirmed present as `thm` entries)
- **Export artifact**: `1,202,885,439` bytes (`22,026,673` lines), SHA-256 `18c0343d61a656fd0fdaefca15a755fa6192d5b6d121d268565957c6176364e7`, exported in `37s`
- **All axioms present in entire export**: `['Classical.choice', 'Quot.sound', 'propext']` (strictly standard axioms only; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms)
- **Kernel 1 (`Lean v4.34.1` + `leanchecker`)**: **PASS** — `--trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all 20/20 authored `.lean` files; `leanchecker` exit `0` on all 19/19 leaf modules (`Chunk00`–`Chunk12`, `FactorialStep`, `CyclicBound`, `SieveCore`, `FiniteSieve`, `Main`, `verification.SemanticBridge`)
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, `109.31s`, peak RSS `26.92 GB`, **`con-ron: accepted 116566 declarations (--verified)`**
- **Kernel 3 (`nanoda_bin 0.4.19`)**: **PASS** — exit `0`, `193.14s`, peak RSS `2.48 GB`, **`Checked 120408 declarations with no typechecker errors`** (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`)

## Verified Declarations (9/9 Present in Export)

1. `Erdos398.erdos_398`
2. `JSP000328.brocard_ramanujan_positive`
3. `JSP000328.brocard_ramanujan_pairs`
4. `JSP000328.brocard_iff`
5. `JSP000328.no_brocard_ge_25000`
6. `JSP000328.no_brocard_8_to_25000`
7. `JSP000328Audit.ambient_erdos_398_formal_conjectures`
8. `JSP000328Audit.ambient_jsp_000328_positive_integers_catalog`
9. `JSP000328Audit.ambient_brocard_ramanujan_integer_solutions`

## Raw External Kernel Outputs

### Export Header & Integrity Scan
```text
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"5045d0056413266e57c625dcd7c365b10e377c52","version":"4.34.1"}}}
BYTES=1202885439
LINES=22026673
SHA256=18c0343d61a656fd0fdaefca15a755fa6192d5b6d121d268565957c6176364e7
FOUND TARGETS: 9/9
ALL AXIOMS IN EXPORT: ['Classical.choice', 'Quot.sound', 'propext']
```

### `con-ron --verified --jobs=8`
```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 116566 declarations (--verified)
time=109.31s rss=26923088KB exit=0
```

### `nanoda_bin 0.4.19`
```json
{
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
```
```text
Checked 120408 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
time=193.14s rss=2476236KB exit=0
```

*(Note: `"Unable to print axioms"` is a standard `nanoda_bin` pretty-printer message when axiom enforcement is active; `unpermitted_axiom_hard_error: true` strictly rejects any declaration depending on any axiom outside `["propext", "Classical.choice", "Quot.sound"]`, and independent parsing of the export file confirmed those three are the only `axiom` records in all 22,026,673 lines.)*
