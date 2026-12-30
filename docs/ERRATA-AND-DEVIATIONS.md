# Errata and deviations

This record compares the Lean files with the [30 December 2026 manuscript](../paper/main.pdf), identified by its hash in [SHA256SUMS.txt](../SHA256SUMS.txt). Page and section numbers refer to that version. Each numbered item counts once. We reserve errata for errors in the stated mathematics and list changes of scope, convention or proof as deviations. We found no erratum affecting Theorems 1 and 3. The [axiom reports](../proof/replay.log) use only the standard Lean axioms of propositional extensionality, classical choice and quotient soundness.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| When Do Standard and Maximal Quantum Divergences Agree? | 0 | 3 |

## Manuscript

### Errata

None identified.

### Deviations

1. **Section 1, Theorem 1.** The text cites the endpoint argument for the measure in Hiai and Mosonyi, equation (2.2). [HMHalfLine](../proof/HMHalfLine.lean) and [HMFrom22](../proof/HMFrom22.lean) explicitly derive the representation used in the proof from the positive-argument formula, the weighted integrability condition and continuity at zero. The initial representation theorem for operator convex functions remains a cited input.
2. **Section 3, Theorem 3.** The paper takes limits in fixed eigenbases. Lean needs only a lower bound for the limiting gap. [HMPetzLimit](../proof/HMPetzLimit.lean) uses the Sylvester equation to show that regularization cannot raise the standard kernel. [HMRegular](../proof/HMRegular.lean) combines this bound with convergence of the maximal kernel. Both arguments assume two finite limits along a common positive sequence.
3. **Appendix A, maximal divergence.** The Lean calculation uses an invertible congruence on the support. [HMConnect](../proof/HMConnect.lean) proves that the resulting spectral sum equals the trace formula. [HMTheorem](../proof/HMTheorem.lean) states the comparison in that trace formulation.
