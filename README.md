# Turbulence and splitting of Borel extensions of Euclidean space

Zirun Nie, Qiuzhen College, Tsinghua University · 19 December 2026 · Version 1.0

[Paper](paper.pdf) · [Source](paper.tex) · [Article page](https://ghoulrabbit.github.io/real-extension-splitting/) · [Version 1.0](https://github.com/GhoulRabbit/real-extension-splitting/tree/v1.0) · [Partial Lean verification](lean/README.md)

## Borel primitives for symmetric cocycles on Euclidean space

When does a symmetric Borel cocycle on real space have a Borel primitive?

Linus Richter asks about uncountable coefficients and dependence on the dimension in [Questions 5.1 and 5.2, arXiv:2505.07216v1](https://arxiv.org/abs/2505.07216v1). We use abelian extensions, so the cocycles are symmetric. The equivalences fix the two end groups.

* For a standard Borel abelian group G, the extension group over real d-space is a real vector space, canonically the d-fold power of the one-dimensional group in the given coordinates.
* For Polish G, coboundaries are dense for local convergence in measure. Either all classes vanish or the coboundary action is turbulent and the quotient has real dimension continuum. In the latter case no assignment of countable structures by a Borel map classifies the extensions up to isomorphism of the structures.
* The exact Borel classes of proper splitting loci are all the nonclosed entries of [Lupini's subgroup classification, arXiv:2202.01965v2](https://arxiv.org/abs/2202.01965v2). They occur already inside any prescribed uncountable Polishable subgroup of the real line. A common family of carries taking values in a fixed compact set of Hausdorff dimension zero suffices. On one fixed space of inputs the corresponding equivalence relations are pairwise distinct up to Borel bireducibility.

The first assertion includes non-Polishable standard Borel coefficients. The topological classification requires Polishable coefficients. An intrinsic characterization of all coefficients giving vanishing remains open here.

## 欧氏空间上 Borel 扩张的分裂

欧氏空间上的 Borel 扩张何时分裂？

这篇预印本研究 Richter 的问题 5.1 和 5.2。对标准 Borel 阿贝尔系数群，实数直线上扩张群的有限次幂给出有限维情形。对可赋予相容波兰群拓扑的系数群，只要有一个扩张不分裂，就存在连续统多个实线性无关的类，且等价关系具有湍流性。固定进位公式和取值紧集，只改变允许原函数取值的实数子群，就能实现所有可能的非闭分裂复杂度。

## Reproduction

Compile [paper.tex](paper.tex) twice with XeLaTeX and the Times New Roman and TeX Gyre Termes Math fonts. Run `python check.py` with Python 3. The [script](check.py) uses only the standard library. It checks 35,937 scalar triples, 1,875 vector pairs and 5,000 weighted coordinates with exact rational arithmetic. The scalar carry counts for −1, 0 and 1 are 160, 833 and 96. These counts include ties at half-integers.

The [Lean instructions](lean/README.md) and [verification record](lean/verification.txt) specify which 18 algebraic statements were checked. Proofs involving topology, measure and descriptive set theory are in the manuscript.

## Citation

Zirun Nie (2026). *Turbulence and splitting of Borel extensions of Euclidean space*. Preprint, version 1.0. https://github.com/GhoulRabbit/real-extension-splitting/tree/v1.0

I set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, developed the constructions and proofs, reviewed the literature, wrote the manuscript, and prepared the finite checks and partial Lean verification.
