# Dust-Induced Mass Selection

Independent research branch for Paper 4. Frozen FHT-7113 baseline, Lean 4.36.0.

## Status
The baseline is archived; the new MS01 algebraic certificate is pending CI. No mass selection theorem is claimed.

## Research
For nonconstant periodic backgrounds with a′² = C + Da − Ka² − λa⁴, λ > 0 and D ≠ 0, investigate whether positive masses admitting a nonzero traceless polynomial periodic invariant are exactly m = √λ. The Hadamard equivalence requires a separate proof.

## Verification
Upload the entire directory contents (including .github and .gitattributes) to a new repository. Actions runs on push or manual dispatch. Only FHT_MassSelection.lean changes during research. Each new theorem needs its own #print axioms command. The workflow checks listed reports, not completeness of registration of all declarations. The first run compiles the frozen baseline; the core cache is reused later.

The original archive metadata and log are retained under reference/. The workflow is adapted from FHT-7113.
