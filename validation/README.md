# Verification evidence

Run the commands in the [project README](../README.md) from the project root.

| File | Meaning |
| --- | --- |
| [verification.json](verification.json) | Latest check mode and fresh selected axiom reports |
| [axioms.log](axioms.log) | Raw Lean output from [AuditPaper.lean](../scripts/AuditPaper.lean) |
| [proof-manifest.json](proof-manifest.json) | Original source/artifact hashes, declaration statuses and 2806 public baseline axiom records |
| [baseline-axioms.log](baseline-axioms.log) | Preserved cumulative axiom audit, hash-checked by the script |
| [paper-map.json](paper-map.json) | Paper results mapped to actual declarations and files |
| [cleanup.json](cleanup.json) | Development archive hash and cleanup record |
| [lake-config.json](lake-config.json) | Lake configuration elaboration and module-selection check |
| [integrity-audit.json](integrity-audit.json) | Fresh expanded-statement, kernel-body and all-declaration axiom audit results, with source rebuild scope and evidence hashes |
| [integrity-axioms.log](integrity-axioms.log) | Output from the expanded main statement check and its axiom reports |
| [kernel-audit.log](kernel-audit.log) | Successful direct kernel checks of 5,144 theorem bodies and 847 definition/opaque bodies |
| [all-axioms-audit.log](all-axioms-audit.log) | Standard-axiom-only result for all 6,015 retained declarations |
| [post-build-artifact-check.json](post-build-artifact-check.json) | All 518 cached artifacts still match the original baseline after the partial rebuild |

The manifest consolidates previous compiler evidence; JSON alone is not
a proof check. Cached verification checks source/artifact hashes and runs
fresh standard `#print axioms` reports for the conclusions. `--build` builds
with Lake first, without requiring original Windows artifacts to match.
Three compiled private helpers lack separate individual axiom reports; see
[the status page](../docs/RESULT_STATUS.md).
They are included in the fresh grouped kernel and axiom checks in the
[integrity audit](../docs/INTEGRITY_AUDIT.md); the original individual baseline
records are preserved.

Upstream reference texts and provenance receipts remain in `library-reference/`
and named reference JSON files. They are not imported proofs. See
[PROVENANCE.md](../docs/PROVENANCE.md) for attribution. Older build attempts
and milestone receipts are in the [archive](../archive/README.md).
