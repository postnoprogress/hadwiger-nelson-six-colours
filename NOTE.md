# Hadwiger–Nelson problem: Six colours suffice for every unit-distance graph in the plane with at most 18,132 vertices

*Maximilian Wagner, with Claude (Anthropic). 20 December 2026. Version 1.0, doi:10.5281/zenodo.25459312. Data, programs and a Lean 4 project: <https://github.com/postnoprogress/hadwiger-nelson-six-colours> (see `README.md`).*

**Abstract.** The Hadwiger–Nelson problem asks for the chromatic number of the plane, which is 6 or 7 (at most 7
classically; at least 6 by a preprint of September 2026 with a Lean proof [8]); a unit-distance graph that is not
6-colourable would show that it is 7. We show that every unit-distance graph in the Euclidean plane with at most
18,132 vertices is 6-colourable, without citing any outside theorem. We use the frame of O'Neill, Kirkby, Astra
and Fable [7] (blank vertices plus monochromatic edges of a randomly placed colouring, counted with an upper bound
for the number of edges). The proof starts from a periodic partial 6-colouring with uncoloured density
$q_0 \approx 5.9061856617 \cdot 10^{-5}$, colours 1,554 small convex patches inside its holes, and bounds, for a random
rigid motion, the expected number of uncoloured vertices plus monochromatic edges below 1, using only the
elementary bound $m \le n(1+\sqrt{8n-7})/4$ on the number of edges. Two inequalities for the concrete colouring
(blank density at most $q$; probability at most $p$ that a random unit segment has both ends of one colour) are
reduced in this note, on paper (Lemmas B and C), to sums of areas of polygons, which two programs that share no
code bound in exact rational arithmetic. From these two inequalities, the rest (the edge bound, the probability
space of the random placement, the union bound over vertices and edges, the final arithmetic) is proved in Lean 4,
and so is the existence of a periodic partial 6-colouring with uncoloured density at most $q_0$. With the
unit-distance bound of Ágoston and Pálvölgyi [1], which we cite and do not check, the same data give the bound
18,561. The density of the pattern is not a record: R. Chen [2] published the same pattern earlier and
with a better density; we found ours independently.

## 1. Results

A *periodic partial 6-colouring* consists of a lattice $\Lambda = \mathbb Z a + \mathbb Z b \subset \mathbb R^2$ and six
$\Lambda$-invariant measurable sets $C_0,\dots,C_5$, none of which contains two points at distance exactly 1. Its
uncoloured density is the density of $\mathbb R^2 \setminus \bigcup_i C_i$.

**Theorem 1 (the pattern).** There is a periodic partial 6-colouring whose colour classes are the interiors of 12
polygons with rational corners and their translates, with uncoloured density

```math
q_0 = 217113033206852707823570117347257/3676027907734493559065647795524861952 \approx 5.9061856617 \cdot 10^{-5},
```

so that $1/q_0 \approx 16931.4013693143$.

Hence (averaging, Pritikin [10]) every unit-distance graph with at most 16,931 vertices is 6-colourable.

**Theorem 2 (main; no cited fact).** Every unit-distance graph in the plane with at most **18,132** vertices
is 6-colourable.

**Corollary 3 (conditional; rests on one cited theorem that is not checked here).** *If* every set of $n$ points in
the plane spans at most $1.94 n^{4/3}$ unit distances (Ágoston and Pálvölgyi [1], Theorem 1 of the arXiv version:
$u(n) \le (29/4)^{1/3} n^{4/3} = 1.93\ldots n^{4/3}$ for every $n$; the journal version was not read), then every
unit-distance graph in the plane with at most 18,561 vertices is 6-colourable. (The same $q$ and $p$ as in Theorem 2, with
$1.94 N^{4/3}$ in place of $M(N)$; the arithmetic is exact and is also checked in Lean, with the cited bound as a
hypothesis: `HN.Relaxed.vertex_bound_18561_of_AP`.)

**Remark (density; not a record).** The uncoloured density $q_0$ of Theorem 1 is **not** the best known. R. Chen's
pattern [2] has $1/q_0 \approx 17005.04$; it is essentially the same pattern (Section 5). Our own re-implementation
of the linear program that Chen describes (Chen's program was not run), with the row-phase split $D = 0.01082$ in
place of Chen's $0.01074$, gives $1/q_0 \approx 17005.12$ (exact certificate checked by our
`tools/check_certificate.py`; it is Chen's construction and is derived from Chen's CC-BY-4.0 data, so it is stated
here and not included in this deposit). We do not use these better patterns in Theorem 2.

**Credit for the method of Theorem 2.** The frame is that of O'Neill, Kirkby, Astra and Fable [7]: a periodic
colouring with blank points and monochromatic unit pairs is placed at random, and the expected number of blank
vertices plus monochromatic edges is bounded with an upper bound for the number of edges; they use an edge ceiling
from crossing numbers (cited facts) and add forest and recolouring credits. Passing from a bound on monochromatic
edges to a bound on vertices by an edge count is the approach of Gwyn and Stavrianos [5], who used Erdős's bound
[4], as de Grey and Parts report in [3], where the estimates of [5] are refined. What is ours: colouring convex
patches inside the holes of a proper partial colouring, and the combination with exact certificates. For the number
of edges we use the classical elementary count (Lemma A) and not the crossing-number ceiling of [7], so that no
cited theorem is needed.

**What is proved in Lean, and what only here.**

- Theorem 1: Lean 4 with Mathlib proves that there is a periodic partial 6-colouring with uncoloured density at most
  $q_0$, and the bound 16,931 (`lean/HN/Main.lean`; one `native_decide` evaluation of a checker proved
  sound). The description by 12 polygons is that of the certificate, which Lean's checker reads; it is not part of
  the Lean statement.
- Theorem 2: Lean proves the counting argument (`lean/HN/Relaxed/`, standard axioms only): the edge bound
  (Lemma A), the probability space of the random placement (the two statements of Lemma C about a placed vertex
  and a placed edge), the union bound over vertices and edges, and the final arithmetic (H5). Its two hypotheses
  on the colour classes are: blank density at most $q$, and the normalised integral of Lemma C at most $p$.
- Proved only in this note, not in Lean: that the concrete colouring satisfies these two hypotheses once
  (H1)–(H4) hold, that is, the remark on overlaps in (H3) (inclusion–exclusion), Lemma B, and the case analysis in
  the proof of Lemma C; and the bounds of "How (H4) is bounded".
- (H1)–(H5) for the concrete colouring are checked by the programs of Section 4.

## 2. The construction

![The pattern i2-16931 in four panels: the period cell with its 12 tiles, a slit-shaped hole, the tip of that hole, and a small hole with its patches](figures/i2-16931-2x2.png)

_**Figure 1.** Top left: the 12 tiles of one period cell and their translates, one colour per colour class, the
lattice cell dashed and the holes circled. Top right: a slit-shaped hole, enlarged. Bottom left: the tip of that
hole, with strips along its sides. Bottom right: a small hole, filled by small triangles. White is uncoloured; the
outlined polygons are the coloured patches, and a patch has the colour it is drawn in._

The pattern (Figure 1) descends from Parts's six-colouring [9]: columns of tiles of height
about $1/2$, three colours on each side of a column line, small holes where four tiles meet. On a period cell
doubled across the columns, the symmetric optimum of Parts's layout is not a local optimum: consecutive column
lines can behave differently, and the hole at each crossing becomes a thin slit. Chen [2] proves the analogous
statement for Parts's curved wall analytically ("split row phases", a gain of order $u^2$). Starting from the
doubled cell, the tile boundaries were refined into more and more straight pieces and re-optimised under the
distance rules, each stage certified exactly; the final stage has 12 tiles with 69 or 71 corners each, six
slit-shaped holes and twelve small holes per period (`data/i2-16931.cert.json`). Counted tile by tile these are 834
corners; they are 654 distinct points per period, because 180 of them are corners of two tiles.

The patches (`data/i2-16931.relaxed.json`, 1,554 convex polygons): small triangles filling the twelve small holes,
and thin strips along the sides of the six slits, each with one of the six colours (mostly the colour of the tile it
lies against). A patch may contain points at distance exactly 1 from a tile or a patch of its colour; this is
allowed and paid for in $p$. The patches were placed by floating-point programs that are not part of the proof.

## 3. Proof of Theorem 2

The frame of this proof (random placement; blank vertices and monochromatic edges counted against an upper bound
for the number of edges) is that of O'Neill et al. [7]; Lemma A replaces their crossing-number edge ceiling.

### The colouring

- A point of the interior of a tile gets the tile's colour.
- A point of no tile that lies in a patch (or a lattice translate of one) gets that patch's colour (if it lies in
  several, that of the first of them in the certificate's order; the bound below covers every choice).
- Every other point is *blank*.

The colouring is $\Lambda$-periodic. Write $F$ for a fundamental cell, $|F| = |\det(a,b)|$.

### Hypotheses

Each is checked exactly (Section 4).

**(H1)** The tiles and their translates have pairwise disjoint interiors; every tile has diameter at most 1; two
different placed tiles of one colour are at distance at least 1, or their union has diameter at most 1.

**(H2)** Every patch is convex, of diameter below 1, and meets every placed tile in a set of area 0.

**(H3)** The blank density is at most $q$, where

```math
q := q_0 - \frac{1}{|F|}\Big(\sum_L \mathrm{area}(L) - \sum \text{overlaps of patches}\Big)
```

(the area of a union is at least the sum of the areas minus the pairwise overlaps; with (H2), the patches add this
much to the coloured area).

**(H4)** The number $p$ satisfies

```math
p \ge \frac{1}{2\pi |F|}\int_0^{2\pi}\Big[ 2\sum_{(L,T)}\mathrm{area}\big((L+e_\theta)\cap T\big) + \sum_{(L,L')}\mathrm{area}\big((L+e_\theta)\cap L'\big)\Big]d\theta
```

where $e_\theta = (\cos\theta,\sin\theta)$, $L$ runs over the patches of one cell, $T$ over all placed tiles of the
colour of $L$, and $L'$ over all placed patches of the colour of $L$ other than $L$ itself (its other translates
included).

**(H5)** $N q + M(N) p < 1$ with $M(n) = n(1+\sqrt{8n-7})/4$ and $N$ = 18,132.

### Lemma A (edge bound)

A unit-distance graph with $n$ vertices has at most $M(n)$ edges, and $M$ is increasing.
(The classical counting argument; cf. P. Erdős [4].)

*Proof.* Two distinct points have at most two common neighbours, since two unit circles with different centres
meet in at most two points. Counting pairs of edges at a common vertex,

```math
\sum_v \binom{d_v}{2} \le 2\binom n2 .
```

By convexity of $x \mapsto x(x-1)/2$,

```math
n\binom{\bar d}{2} \le \sum_v\binom{d_v}2 \qquad\text{with } \bar d = 2m/n ,
```

so $\bar d(\bar d-1) \le 2(n-1)$, i.e. $\bar d \le (1+\sqrt{8n-7})/2$ and $m = n\bar d/2 \le M(n)$. $\square$

### Lemma B (tile pairs)

For every unit vector $e$, there is no point $x$ with $x$ in an open tile $T$ and $x+e$ in
an open tile $T'$ of the same colour (placed tiles; $T = T'$ allowed).

*Proof.* Both are open, so for small $\varepsilon>0$ the points $x-\varepsilon e, x+\varepsilon e \in T$ and
$x+e\pm\varepsilon e \in T'$.

- If $T=T'$ or $T\cup T'$ has diameter at most 1, the points $x-\varepsilon e$ and $x+e+\varepsilon e$ are at
  distance $1+2\varepsilon$, a contradiction.
- Otherwise $T \neq T'$ are at distance at least 1 by (H1), but $x+\varepsilon e$ and $x+e-\varepsilon e$ are at
  distance $1-2\varepsilon$. $\square$

### Lemma C (random placement)

Let $\theta$ be uniform on $[0,2\pi)$ and $t$ uniform on $F$, independent; let $\phi(z) = R_\theta z + t$.

For a fixed point $u$, $\phi(u)$ is uniform on $F$ modulo $\Lambda$, so $\Pr[\phi(u)\text{ blank}] \le q$ by (H3).

For fixed $u,v$ with $|u-v|=1$, $\phi(v)-\phi(u) = e$ is a uniform unit vector and $\phi(u)$ is uniform modulo
$\Lambda$ and independent of $e$; so

```math
\Pr[\phi(u),\phi(v)\text{ coloured alike}] = \frac1{2\pi|F|}\int_0^{2\pi}\mathrm{area}\lbrace x\in F: x, x+e_\theta \text{ coloured alike}\rbrace d\theta \le p .
```

*Proof of the inequality.* If $x$ and $x+e$ are coloured alike, then by Lemma B at least one of them lies in a
patch and outside the tiles. There are three cases:

- $x \in L$ and $x+e \in T$;
- $x\in T$ and $x+e \in L$ (the same as the first case for $-e$, whence the factor 2 after integrating over $\theta$);
- $x \in L$, $x+e\in L'$ ($x$ and $x+e$ cannot lie in one patch, whose diameter is below 1).

Points of $F$ are counted with all translates of tiles and patches, so the union bound gives (H4). Boundary points
of tiles form a null set. $\square$

### Proof of Theorem 2

Let $G$ have $n \le N$ vertices and $m$ edges; $m \le M(n) \le M(N)$ by Lemma A. Place $G$ by $\phi$. The expected
number of blank vertices plus edges with both ends coloured alike is at most

```math
nq + mp \le Nq + M(N)p < 1
```

by Lemma C and (H5). So for some $\phi$ there is none: every vertex is coloured, and the ends of every edge get
different colours. $\square$

*Corollary 3* is the same argument with $1.94 n^{4/3}$ in place of $M(n)$ (both increasing in $n$).

### How (H4) is bounded

Write

```math
e(s,t) = s\Big(\frac{1-t^2}{1+t^2}, \frac{2t}{1+t^2}\Big), \qquad s=\pm1,\ t\in[-1,1] .
```

This runs once through the unit circle, and the angle of an interval $[t_1,t_2]$ is at most
$2(t_2-t_1)/(1+t_{\min}^2)$, where $t_{\min}$ is the least $|t|$ on the interval.

**Patch–tile pairs.** For each patch $L$, placed tile $T$ of its colour and interval $I$ of directions (the
certificate offers a subdivision), let $W_I$ be an exactly computed convex polygon containing $L+e$ for every $e$
with parameter in $I$. Then on $I$

```math
\mathrm{area}((L+e)\cap T) \le \min(\mathrm{area}(L), \mathrm{area}(T\cap W_I)) ,
```

and the integral is at most the sum over $I$ of angle times this bound.

**Patch–patch pairs.** (Lemma D) For patches of diameters $d, d' \le 1/5$,

```math
\int \mathrm{area}((L+e)\cap L') de \le 1.01\min(\mathrm{area}(L)\cdot d', \mathrm{area}(L')\cdot d) ,
```

since for $x\in L$ the directions $e$ with $x+e\in L'$ lie in an arc of angle $2\arcsin(d'/2) \le 1.01 d'$.

(Lemma E) For any finite family of direction intervals covering the circle, each with a set
$Q_I \supseteq (L+e)\cap L'$ for all $e$ in $I$, the integral is at most

```math
\sum_I \text{angle}(I)\cdot\min(\mathrm{area}(L), \mathrm{area}(L'), \mathrm{area}(Q_I)) ;
```

the program builds this family itself. A pair is charged the smaller of the two bounds. Pairs whose corners are all
less than 1 apart, or whose boxes are more than 1 apart, contribute 0.

## 4. Verification

- **(H1) and $q_0$:** `tools/check_certificate.py` (exact; standard library).
  Result: CERTIFIED, $q_0$ = 217113033206852707823570117347257/3676027907734493559065647795524861952.
- **(H2)–(H5), program 1:** `tools/check_relaxed.py`.
  Result: $q \le$ 5.2393358857e-05 (rounded up; the exact fraction is in `expected/`), $p \le$ 2.8868682665e-08,
  $N$ = 18132. The program prints its exact fraction for $p$ rounded to nearest; here one unit is added in
  the last digit.
- **(H2)–(H5), program 2:** `tools/check_relaxed_2.py`.
  Result: the same exact $q$; $p \le$ 2.8514029730e-08 as printed by the program (its exact fraction rounded to
  nearest); $N$ = 18143.
- **Theorem 1** (existence of a periodic partial 6-colouring with uncoloured density at most $q_0$, and the bound
  16,931; not the description by 12 polygons): Lean 4 + Mathlib, leanprover/lean4:v4.34.1 (`lean/`),
  `HN.Main.six_colouring_up_to_density`, `HN.Main.unit_distance_graphs_le_16931`.
- **The counting argument of Theorem 2** (Lemma A, the placement statements of Lemma C, the union bound and the
  arithmetic, from the two hypotheses blank density at most $q$ and monochromatic probability at most $p$), and
  Corollary 3 from the cited bound: Lean 4 + Mathlib (`lean/HN/Relaxed/`), standard axioms only,
  `HN.Relaxed.vertex_bound_18132`, `HN.Relaxed.vertex_bound_18561_of_AP`.
- **The step from (H1)–(H4) to these two hypotheses** (the remark in (H3), Lemma B, the case analysis of Lemma C):
  Section 3 of this note only.

The two programs share no code. The first version of program 2 (`tools/check_relaxed_2_slow.py`) was written from
the specification (`FORMATS.md`) alone; its fast version (`tools/check_relaxed_2.py`), which gives the verdict, was
written after its author had seen the first version of program 1. The programs test the convexity of every patch
in full and the range of the colours.

Both programs use only integers and fractions; $\pi$ and square roots are rounded in the safe direction.
Program 1 takes as $W_I$ the box of $L+e_c$ ($e_c$ the direction at the middle of $I$, $r$ the width of $I$) widened by $r$, cut by
half-planes that push the sides of $L+e_c$ outwards by $r$ across $e_c$ and by $r^2/2$ along it; for patch pairs it
uses Lemmas D and E (3' and 3'' in its header). Program 2 takes the Minkowski sum of $L$ with the triangle spanned by the end points of the arc
and the intersection of their tangents, caps each term by $\mathrm{area}(L)$, refines intervals adaptively, and bounds
patch pairs by the same clipping with its own subdivision. The certificate offers 2,435,591 direction intervals;
program 2 also searches, with its own subdivision, for patch–tile pairs the certificate might leave out: it found and charged 3 intervals itself.
The two bounds for $p$ differ; both are upper bounds, and we claim the smaller $N$. With $N$ = 18,132:
$Nq \approx$ 0.949996, and program 1 uses $M(N) \le$ 1,731,606 (the square root rounded up to an integer).
Controls run with the programs (not part of the proof): spoiled certificates are refused; separate floating-point
(Monte Carlo and numerical-integration) estimates of the patch–tile and patch–patch parts of $p$ lie below both
exact bounds.

**The ladder.** Earlier certificates on the same pattern (exact values, $q$ shown rounded; program 1 in its
successive versions, program 2 where it was run):

- 57 patches (triangles in the 12 small holes): $q \approx$ 5.6492092753e-05; $N$ = 17,236 (program 1), 17,274
  (program 2).
- 120 patches (triangles in all 18 holes; `data/examples/i2-16931.all.relaxed.json`): $q \approx$ 5.5856080368e-05;
  program 1: 17,396 (first version), 17,482 (final version); program 2: 17,454 (first version), 17,491
  (final version).
- 626 patches (triangles; strips along the slits): $q \approx$ 5.3200179605e-05; program 1: 17,606, then 17,820;
  program 2 was not run.
- 1,112 patches (bisected triangles; strips): $q \approx$ 5.2882096349e-05; $N$ = 17,944 (program 1), 18,054
  (program 2).
- 1,554 patches (finer triangles and intervals; strips; **this deposit**): $q \le$ 5.2393358857e-05;
  program 1: 18,035, then **18,132**; program 2: **18,143**.

## 5. Comparison

| source | uncoloured density | vertices 6-colourable |
|---|---|---|
| Pritikin 1998 [10] | $\approx 1.61\cdot 10^{-4}$ | 6,197 |
| Parts 2020 [9] | $\approx 1.43\cdot10^{-4}$ | 6,992 |
| O'Neill, Kirkby, Astra, Fable 2026 [7] | blank $\approx 7.12\cdot10^{-5}$ plus $p$ | 10,689 |
| Moenius 2026 [6] | – | 10,824; edges 330,103 |
| Chen 2026 [2] | $\approx 5.8806\cdot10^{-5}$ (1/q₀ ≈ 17005.04) | 17,005; 17,040; 17,174 |
| this note, Theorem 1 | $\approx 5.9061856617 \cdot 10^{-5}$ (1/q₀ ≈ 16931.40) | 16,931 |
| this note, Theorem 2 | blank $\le 5.2393358857 \cdot 10^{-5}$ plus $p$ | **18,132** |
| this note, Corollary 3 | the same | 18,561 |

The methods:

- Pritikin [10]: partial colouring, averaging.
- Parts [9]: curved brick wall, averaging.
- O'Neill, Kirkby, Astra, Fable [7]: Parts-type colouring with monochromatic pairs allowed
  ($p \approx 7.09\cdot10^{-7}$), counting with an edge ceiling, forest and recolouring credits.
- Moenius [6]: its own description; not checked by us.
- Chen [2]: doubled-cell brick wall; 17,005 by averaging, 17,040 by counting with forest credits, 17,174 with
  [7, Thm 2] in addition.
- This note, Theorem 1: the same pattern, averaging (Lean).
- This note, Theorem 2: patches, counting with Lemma A, no cited fact.
- This note, Corollary 3: the same, with the bound of [1] (cited).

Chen's 17,174 uses the edge bound 245,510 of [7, Theorem 2] and may rise with a larger edge bound (such as that of [6]).

The chromatic number of the plane has long been known to be at most 7, and since 2018 to be at least 5 [11]. The
preprint [8] excluded five colours and so left six as the open case; this is how [7] introduces the problem of
bounding the size of a unit-distance graph that is not 6-colourable.

**Timeline.** R. Chen deposited essentially the same pattern (the same layout and holes up to a rigid motion, by a
numerical comparison; better converged) on Zenodo on 18 December 2026 at 15:36 UTC; we certified ours on the same
day at about 16:10 UTC without knowledge of that deposit, which we found on 20 December 2026.

## 6. Limits and open questions

- The patches of this version are not the best possible on this pattern; a larger set will follow in a later
  version.
- Possible directions, none of them worked out: re-optimising the pattern itself for the counting argument (tiles
  and patches jointly) rather than for its density; Chen's forest credits for pairs of blank points, combined with
  the patches (Chen's own gain from them is 0.2 %); a smaller edge bound (Corollary 3 shows the effect of one).
- A Lean checker for the patches and the interval bounds, and a Lean proof of Lemma B and of the case analysis of
  Lemma C, would remove the reliance on the two programs and on the paper proof for (H2)–(H4).
- Prior-work search: on 20 December 2026 we found no public bound above 17,174. Searched among others: Zenodo, arXiv, GitHub, the tables of contents of *Geombinatorics* up to volume XXXVI(2) (October 2026), the Polymath16 blog threads (comments up to 19 December 2026) and the website of [7]; not read: the Polymath16 wiki and one note in *Geombinatorics* XXXV(4) of which only the title was available.
- The result does not decide the chromatic number of the plane. A certificate of this kind gives a finite bound only: as long as $q > 0$ or $p > 0$, the inequality $Nq + M(N)p < 1$ fails for large $N$. It enlarges the class of graphs known to be 6-colourable and says nothing about whether some larger graph needs seven colours. Whether colourings of this kind exist with $q$ and $p$ arbitrarily small is open; if they do, six colours suffice for every finite unit-distance graph.

## 7. How the work was done and checked

Claude (Anthropic) is a co-author: AI assistance was used in the research, the programming, the checking and the
writing. Every number in the theorems was accepted only from exact programs or Lean, and the vertex bound only
after a second program confirmed it. The two programs share no code; the second program's first version was
written from the specification alone, and its fast version, which gives the verdict, after its author had seen the
first version of the first program (Section 4). So far the work has been re-checked only by independent AI
sessions; it has not been peer reviewed.

## References

- [1] P. Ágoston, D. Pálvölgyi, An improved constant factor for the unit distance problem, *Studia Sci. Math.
  Hungar.* 59(1) (2022) 40–57, doi:10.1556/012.2022.01517; arXiv:2006.06285 (the constant is taken from Theorem 1 of
  the arXiv version; the journal version was not read).
- [2] R. Chen (with ChatGPT and Gemini), A periodic partial six-colouring of the Euclidean plane, Zenodo,
  18 December 2026 (the files with the counting bounds 17,040 and 17,174 were added on 19 December 2026),
  doi:10.5281/zenodo.25389679.
- [3] A. D. N. J. de Grey, J. Parts, On lower bounds of the order of k-chromatic unit distance graphs,
  *Geombinatorics* 32(2) (2022) 72–74; arXiv:2303.14714.
- [4] P. Erdős, On sets of distances of n points, *Amer. Math. Monthly* 53 (1946) 248–250.
- [5] H. Gwyn, J. Stavrianos, A finite graph approach to the probabilistic Hadwiger–Nelson problem,
  *Geombinatorics* 32(1) (2022) 5–28; arXiv:2008.07987.
- [6] M. Moenius, Six colours suffice for every unit-distance graph with at most 10,824 vertices or 330,103 edges,
  GitHub repository doubleMcyber/hadwiger-nelson-finite, 17 December 2026 ("living repository"; its own
  description, not checked by us).
- [7] C. O'Neill, M. Kirkby, Astra, Fable, Six colours suffice for every unit-distance graph with at most 10,689
  vertices or 245,510 edges, preprint, 24 November 2026, https://charlesponeill.com/maths-releases/hadwiger-nelson/.
- [8] OpenAI, The Euclidean plane is not five-colorable, OpenAI Math Release preprint, 23 September 2026, GitHub
  repository openai/math (with a Lean 4 formalisation; not refereed at the time of writing).
- [9] J. Parts, What percent of the plane can be properly 5- and 6-colored?, *Geombinatorics* 30(1) (2020) 25–39;
  arXiv:2010.12668.
- [10] D. Pritikin, All unit-distance graphs of order 6197 are 6-colorable, *J. Combin. Theory Ser. B* 73(2) (1998)
  159–163, doi:10.1006/jctb.1998.1819.
- [11] A. Soifer, *The New Mathematical Coloring Book*, Springer, 2024, doi:10.1007/978-1-0716-3597-1.
