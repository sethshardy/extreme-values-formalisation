# Sources, ports and licences

The author's current [manuscript](../source/manuscript.tex) and
[bibliography](../source/bibl.bib) are the mathematical source of the project.
They have not been edited by the reader cleanup. Bibliographic attributions
are the manuscript's; this cleanup does not independently verify every cited
theorem number.

The project pins Lean 4.24.0 and Mathlib commit
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Imported zeta, Gamma, characters,
L-functions, analytic order and ordinary analysis are actual library definitions.
Downloaded reference files are not imported as Lean proofs.

## Adapted formal sources

| Source | Retained local work and attribution |
| --- | --- |
| Newer Mathlib Chebyshev development, v4.27.0 | [Chebyshev.lean](../HardySupport/ChebyshevLower.lean) and [ChebyshevLower.lean](../HardySupport/ChebyshevLower.lean). Original headers retained. [Downloaded reference](../validation/chebyshev-v4.27-reference.txt), Apache 2.0 [licence](../third_party/mathlib-LICENSE). |
| Mathlib commit `0867942e5a66912b3b3a2fe9d7f7201ead9bbdde` | Wiener--Ikehara and Schwartz compact-support arguments adapted in [WienerIkehara.lean](../HardySupport/WienerIkehara.lean) and [SchwartzCutoff.lean](../HardySupport/SchwartzCutoff.lean). See [Wiener receipt](../validation/wiener-ikehara-reference.json), [Schwartz receipt](../validation/schwartz-compact-support-reference.json) and [port provenance](../validation/wiener-port-provenance.json). Apache 2.0 licence and author headers retained. |
| PrimeNumberTheoremAnd commit `23b6db9d0c3ecc6093fe86b360b854b3e4ea2a9e` | Sieve modules adapted to the original pin, and a proved one-sided sum/integral comparison in [WienerCompat.lean](../HardySupport/WienerIkehara.lean). Exact modules, URLs and hashes: [sieve provenance](../validation/pnt-sieve-provenance.json), [Wiener reference](../validation/pnt-wiener-reference.json). [Licence](../third_party/PNT-LICENSE). |
| PrimeNumberTheoremAnd commit `127b50e33f6033e2147921167a117af96d9ba4ea` | First-order Euler--Maclaurin and zeta continuation arguments. [Exact provenance](../validation/zeta-growth-port-provenance.json) and [licence](../third_party/PNT-LICENSE). |
| Formal Math commit `16a5ce41304fcdaea4e0be7c132e1c361dc26da5` | Gamma reference material and compatibility work, with exact adapted files and hashes in [the Gamma provenance record](../validation/library-reference/formal-math-gamma-pin.json). [Licence](../third_party/FORMAL_MATH_LICENSE). |

All existing copyright and author headers in the retained Lean sources are
unchanged. Reference receipts may refer to historical progress reports now
stored in the [development archive](../archive/README.md). The reference texts,
commit identifiers and licence files remain available outside that archive.

The archive also preserves the original library-search receipts. Their status
and blueprint hashes describe the checkpoints when they were written; the
current proof status is [RESULT_STATUS.md](RESULT_STATUS.md).
