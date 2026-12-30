# When Do Standard and Maximal Quantum Divergences Agree?

Samuil Petkov · École normale supérieure, Université PSL · 30 December 2026

[Hexagon 2612.12607v1](https://hexagonmath.org/2612.12607v1) · [Paper, 6 pages](paper/main.pdf) · [LaTeX](paper/main.tex) · [Guide to the Lean proofs](proof/README.md) · [References](SOURCES.md)

For commuting quantum states we can measure a classical divergence in a common eigenbasis. The standard and maximal quantum extensions then give the same answer. When else can that happen?

For a continuous operator convex function on the nonnegative half-line, in finite dimension and with both divergences finite, **equality holds exactly when the matrices commute or the function is a polynomial of degree at most two**. [Page 2](paper/main.pdf#page=2) shows how changing a quadratic by one denominator separates the two answers for the same pair of states. [Lemma 2](paper/main.pdf#page=3) expresses the gap for a rational kernel as a sum of squares.

This addresses the support condition discussed by [Hiai and Mosonyi after Theorem 4.3](https://arxiv.org/pdf/1604.03089#page=31). A single interior kernel suffices for strict comparison.

## Formal results

[HMTheorem](proof/HMTheorem.lean) proves the comparison and equality criterion under support inclusion. [HMRegular](proof/HMRegular.lean) treats arbitrary supports given finite limits along a common positive sequence. [HMFrom22](proof/HMFrom22.lean) takes the positive-argument integral formula, weighted integrability and continuity at zero as its scalar hypotheses. [HMEntropy](proof/HMEntropy.lean) also treats $x\log x$ directly.

The representation theorem for general operator convex functions and the existence and identification of the finite regularized limits are external inputs. Equality of two infinite values is outside the statement.

## Reproduction

The [replay record](proof/replay.log) covers 24 Lean modules and 125 named declarations including definitions. [Audit.lean](proof/Audit.lean) requests the axiom reports. The [replay script](proof/replay.py) accepts only propositional extensionality, classical choice and quotient soundness.

With Python 3.10 or later, from the repository root, run

```sh
python -I -S -B verify.py
python -I -X utf8 -B proof/replay.py --hashes
```

The first command checks the examples using fractions. [Expected output](examples.txt) is included. The second verifies the Lean package hashes without running Lean.

For a full replay use Lean 4.37.1 and [Mathlib at 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). In a separate checkout of that Mathlib revision, restore its dependency cache with `lake exe cache get` if needed. From that checkout, substitute the absolute path of this repository in the command below.

```sh
lake env python -I -X utf8 -B "/path/to/quantum-divergence-equality/proof/replay.py"
```

This compiles the project in an empty temporary directory, checks the axiom reports and runs the Lean kernel checker. To build the article, run `pdflatex -halt-on-error main.tex` three times in `paper/`.

## Errata and deviations

The [comparison with the manuscript](docs/ERRATA-AND-DEVIATIONS.md) records 0 errata and 3 differences in scope, formulation or proof.

## Citation and licenses

Please cite Samuil Petkov, *When Do Standard and Maximal Quantum Divergences Agree?* (2026), [companion repository](https://github.com/SamPetkov/quantum-divergence-equality). The manuscript describes the role of AI in the research and writing.

The paper, its LaTeX source and any included figure are © 2026 Samuil Petkov, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs, scripts and supporting documentation are distributed under the [Apache License 2.0](LICENSE).
