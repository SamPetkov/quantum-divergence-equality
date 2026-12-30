# When Do Standard and Maximal Quantum Divergences Agree?

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof and replay](proof/README.md)

## Reading and verification notes

The main argument is the scalar weighted variance on page 3. The trace step deals with the entries lost at zero eigenvalues. The proof on page 4 uses a positive limit at each fixed kernel before applying Fatou’s lemma. The cited classical integral representation and the classification of when both values are finite are external inputs.

## Sources in order of use

1. [Petz](https://arxiv.org/abs/0909.3647) — The opening classical definition and the passage to quasi-entropies.
2. [Petz](https://doi.org/10.1016/0034-4877(86)90067-4) — Checked the original journal record, volume, year and pages. The precise spectral formula is also in [3].
3. [Hiai and Mosonyi](https://arxiv.org/abs/1604.03089) — Eq. (2.2), the endpoint integrability condition on p. 8, Corollary 3.4, Definition 3.21, Propositions 3.22 and 3.29. The support question appears immediately before Proposition 4.7 on p. 31. The bibliography uses article number 1750023.
4. [Nussbaum and Szkoła](https://arxiv.org/abs/quant-ph/0607216) — The two spectral probability distributions used in hypothesis testing. The journal copy gives pages 1040–1057.
5. [Androulakis and John](https://arxiv.org/abs/2308.02929) — Theorem 3.8 identifies the standard spectral sum with the classical divergence of these distributions.
6. [Matsumoto](https://arxiv.org/abs/1311.4722) — Maximal quantum extension. The matrix formula is also explained at the beginning of Section 3.3 in [3].
7. [Effros and Hansen](https://arxiv.org/abs/1309.7701) — Definition and convexity of the noncommutative perspective. Used for terminology, with the support convention in the text.
8. [Hansen and Pedersen](https://arxiv.org/abs/math/0204049) — Background for the matrix convexity inequality.
9. [Hiai, Mosonyi, Petz and Bény](https://arxiv.org/abs/1008.2529) — Theorem 8.1 supplies the related representation at the origin. Its measure differs from the one used in [3, Eq. (2.2)].
10. [Bluhm and Capel](https://arxiv.org/abs/1904.10768) — Remark 3.25 discusses the support restriction in the earlier strictness result.
11. [Hiai](https://arxiv.org/abs/1807.03118) — Theorem 6.4 establishes comparison in von Neumann algebras. The present equality statement is finite dimensional.
12. [Salazar](https://arxiv.org/abs/2511.10817) — Supplementary material, pp. 7–8, defines the weighted left and right multiplication kernel.
13. [Lanier, Béguinot and Rioul](https://arxiv.org/abs/2501.14340) — Eqs. (7)–(12) give the probability distributions and preparation map. Only invertible reference states are used in this paragraph.
14. [Hiai and Petz](https://ems.press/journals/prims/articles/11477) — Background on monotonicity of quasi-entropies. The publisher page supplies DOI 10.2977/PRIMS/79.
15. [Hiai](https://arxiv.org/abs/2304.04361) — The equality problem for monotonicity provides context for the alternative argument.

## Example and scope

For the example on page 2, the spectral weights are all 1/2. Direct fraction arithmetic gives 52/35, 20/11 and gap 128/385. The quadratic gives 5/3 on either side. The example is illustrative. The Lean files prove the general comparison assuming the stated representation. The second theorem takes two finite limits along one positive sequence as hypotheses.
