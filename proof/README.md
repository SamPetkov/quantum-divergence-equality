# When Do Standard and Maximal Quantum Divergences Agree?

## Start with the statement

[HMTheorem.lean](HMTheorem.lean) contains the inequality and its equality criterion for the trace formula in Section 1. For a finite complex matrix pair with ρ and σ positive semidefinite and ker σ contained in ker ρ, equality holds precisely when they commute or the function is a polynomial of degree at most two on the nonnegative half line. No density normalization, common eigenbasis or lower bound on the number of atoms is assumed.

[HMRepresented.lean](HMRepresented.lean) specifies the hypothesis on the function. An arbitrary positive measure on the open unit interval must represent the function up to a common quadratic polynomial, with scalar integrability at every nonnegative argument. The classical operator convex representation theorem supplies this input in the paper. Its derivation from operator convexity is outside Lean. [HMRegular.lean](HMRegular.lean) extends the equality criterion to **arbitrary supports**. The hypothesis finiteLimits means that the two regularized divergences on the support of the sum converge to finite real values along a common positive sequence tending to zero. The result holds for every such sequence. The theorem does not prove that the limits exist, nor does it assign a gap to two infinite values.

The two main comparison theorems are exported. The variance calculation in Lemma 2 is part of the proof of joint_criterion in HMJoint.lean.

## Main steps

1. [HMResidual](HMResidual.lean), [HMBridge](HMBridge.lean) and [KernelEquality](KernelEquality.lean) turn the difference into a variance and identify its zero case. [HMStrict](HMStrict.lean) supplies the spectral resolutions from the Hermitian matrices.
2. [JointSupport](JointSupport.lean) and [HMJoint](HMJoint.lean) allow both inputs to be singular for the individual kernel, with trivial common kernel. [HMMixture](HMMixture.lean) integrates the comparison.
3. [HMCongruence](HMCongruence.lean) constructs B and the nonnegative ratios by simultaneous congruence. [HMStandard](HMStandard.lean) and [HMMaximal](HMMaximal.lean) compute the two finite spectral sums. [HMQuadratic](HMQuadratic.lean) shows that the quadratic moments agree.
4. [HMComparison](HMComparison.lean) proves independence of the congruence, then the comparison for the original spectral definitions under the scalar input.
5. [HMRestriction](HMRestriction.lean) constructs the basis of the support and handles common null vectors. [HMConnect](HMConnect.lean) identifies the congruence with the trace formula via the positive square root. [HMTheorem](HMTheorem.lean) combines the two steps in the single theorem standard_maximal.
6. [HMPetzLimit](HMPetzLimit.lean) solves a Sylvester equation in the original spectral bases. Evaluating the trace in two bases shows that a common positive shift cannot increase the standard kernel. This avoids any continuity assumption on eigenvectors at repeated eigenvalues.
7. [HMMaxLimit](HMMaxLimit.lean) proves convergence of the maximal kernel by continuity of the inverse on the joint support. [HMFatou](HMFatou.lean) proves that a pointwise positive eventual lower bound gives strictness in the limit. [HMRegular](HMRegular.lean) applies these results to the two regularized spectral formulas and compresses the original matrices in arbitrary_finite.

8. [HMHalfLine](HMHalfLine.lean) starts from [Hiai and Mosonyi, Eq. (2.2)](https://arxiv.org/pdf/1604.03089#page=7) on the positive half-line. The coefficient of x − 1 can be any real b, including f′(1). The quadratic coefficient can have either sign. Monotone convergence and right continuity exclude an atom at zero and give the finite inverse moment. The proof uses the image of the weighted measure under t ↦ t/(1+t), including the exact integral at x = 0.
9. [HMFrom22](HMFrom22.lean) gives both comparisons with just the cited positive-argument formula, the weighted integrability in (2.2) and continuity at zero as scalar inputs. The general representation theorem that supplies this formula from operator convexity is external. For arbitrary supports the same finite-limit hypotheses apply.
10. [HMFourPoint](HMFourPoint.lean) replaces the quadratic exception by a test at any four equally spaced nonnegative arguments. The negative third forward difference of each interior kernel is strictly positive, so vanishing for the mixture is equivalent to zero representing measure. The scalar test is exported for both comparison theorems.
11. [HMEntropy](HMEntropy.lean) proves the comparison for x log x directly. An explicit primitive identifies the representing measure with density b on the unit interval. At zero its weighted kernel is identically one. Evaluating at 0, 1, 2 and 4 excludes quadraticity. Consequently equality means precisely that the matrices commute. No integral representation or operator convexity theorem is an input to this example.

## Recorded checks

[The joint replay](replay.log) covers all 24 modules and all 125 entries in the axiom audit.

## Reproduction

The package uses Lean 4.37.1 and [mathlib at 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Use that mathlib checkout with its imports built or restored from cache. From the checkout, run `lake env python -I -X utf8 -B /path/to/quantum-divergence-equality/proof/replay.py`. This compiles the 24 modules into a fresh temporary directory, checks the 125 declarations in [Audit.lean](Audit.lean), then runs the Lean kernel checker over all 24. The count includes definitions. The allowed axioms are propext, Classical.choice and Quot.sound.

For a quick integrity check without Lean, run `python -I -B replay.py --hashes` from the `proof/` directory. This compares the proof sources, combined probe, toolchain and checker against [SHA256SUMS.txt](SHA256SUMS.txt). Preserve LF line endings. The proof directory contains no compiled objects or external dependencies.
