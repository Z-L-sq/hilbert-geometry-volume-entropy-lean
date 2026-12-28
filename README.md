# Hilbert measure and volume entropy of convex hulls of orthogonal disks

[**Read the paper (PDF)**](paper/Hilbert-Measure.pdf) · [LaTeX source](paper/Hilbert-Measure.tex) · [Lean 4 proofs](HilbertAudit/) · [Axiom audit](verify.log)

Can the number of vertices needed to approximate a convex body predict the growth of its Hilbert balls? In four dimensions, two unit disks in perpendicular planes give a counterexample to the identity $\operatorname{Ent}=2a_v$. Approximating each disk by an inscribed regular polygon with $m$ vertices gives a hull with $2m$ vertices and $m^2$ facets. The key step is showing that **every** sufficiently accurate approximation needs many facets.

这份研究笔记用两个正交圆盘的凸包，展示四维 Hilbert 几何中顶点逼近指数与体积熵的差异，并计算以原点为球心的 Busemann 体积渐近式。[核心 Lean 定理](HilbertAudit/Separation.lean)给出了两种最小表示规模的极限。下文列出了机器验证的范围和仍由纸面推导完成的步骤。

## Approximation exponents and flag approximability

For $k$ perpendicular copies of the planar unit disk, their convex hull is

$$
K_k=\left\{ (z_1,\ldots,z_k)\in(\mathbb R^2)^k \ \middle|\ \sum_{i=1}^k \|z_i\|_2\leq 1\right\}.
$$

For each face count, minimize over polytopes within Euclidean Hausdorff distance $\varepsilon$ of the body. The exponent is the lower limit of the logarithm of this minimum divided by $\log(1/\varepsilon)$. For this family the limits exist.

| Body | Vertices | Facets | Complete flags | Volume entropy |
| --- | ---: | ---: | ---: | ---: |
| Two perpendicular disks, convex hull | $1/2$ | $1$ | $1$ | $2$ |
| Two disks, Cartesian product | $1$ | $1/2$ | $1$ | $2$ |
| Convex hull of $k$ perpendicular disks | $1/2$ | $k/2$ | $k/2$ | $k$ |

The examples address the comparison of vertex, facet, face and flag approximabilities discussed by [Vernicos and Walsh](https://arxiv.org/abs/1809.09471). The note uses their entropy theorem and the flag upper bound theorem. A second route to the lower bounds uses [Schneider and Wieacker, Corollary 1](https://doi.org/10.1112/blms/13.2.149) and polarity. The coordinate circles of the hull and the product torus of its polar are farthest-point sets of dimensions $1$ and $k$.

## Busemann volume asymptotics

Use half the logarithm of the cross ratio for Hilbert distance. For balls centered at zero, with $\omega_n$ denoting Euclidean unit ball volume, the paper derives for $k\ge 2$

$$
\mu_{K_k}(B_H(0,R))=\omega_{2k}\frac{2^k(k+2)}{4k+2}e^{kR}+O_k(e^{(k-1)R}).
$$

For $k=2$ the leading coefficient is $4\pi^2/5$. The [supplement on the next term](paper/Second-term.md) gives a negative correction of order $e^R$ and explains the integral estimate used by the Lean remainder theorem.

## What Lean checks

| Entry point | Scope |
| --- | --- |
| [Separation](HilbertAudit/Separation.lean) | `disk_limits` and `two_disk_separation` prove the limits for the minimum number of generators and normalized half-spaces. The construction, bounds and minimization are included. |
| [Exponents](HilbertAudit/Exponents.lean) and [Combined](HilbertAudit/Combined.lean) | The entropy deductions take the finite flag inequalities and the Vernicos–Walsh identity as explicit hypotheses. |
| [Slicing](HilbertAudit/Slicing.lean) and [Fubini](HilbertAudit/Fubini.lean) | A tangent-ball volume identity in any finite-dimensional real normed space with an additive Haar measure. |
| [Density](HilbertAudit/Density.lean) | The change-of-variables map, ellipse derivatives, angular integration, bounds for the weight and coefficient algebra. |
| [Remainder](HilbertAudit/Remainder.lean) | The final four-dimensional radial substitution and error estimate given the stated simplex bound and regularity assumptions. |

The paper supplies the geometric identification of the two minima with vertex and facet counts. The full multivariable change of variables, Dirichlet moments and boundary estimates still rely on written proofs. The volume asymptotic has a **partial formalization**. This is a research draft, with no claim of priority.
## Reproduce the proofs

Use Lean 4.24.0 and Mathlib v4.24.0 with elan, Git, Bash and Python 3. From the repository root run

```bash
lake update
lake exe cache get
lake env bash verify.sh > fresh.log
python3 audit.py fresh.log
```

The [verification script](verify.sh) builds the ten modules and the [audit entry point](HilbertAudit.lean) in a fresh temporary directory. The [recorded run](verify.log) checks 159 public declarations and five private lemmas. Its axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. To inspect the recorded log without rebuilding, run `python3 audit.py`.

The optional [numerical checks](numerics.py) compare direct sampling of exit times with two quadrature formulas. Run `python3 numerics.py` with NumPy and SciPy installed. See [sample output](numerics.log) for the quadrature and sampling errors.

To typeset the paper, run `xelatex Hilbert-Measure.tex` twice in the [paper directory](paper/) with TikZ and Latin Modern installed.
