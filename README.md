# Hadwiger–Nelson problem: Six colours suffice for every unit-distance graph in the plane with at most 18,132 vertices

*Maximilian Wagner, with Claude (Anthropic). 20 December 2026. The research note is [`NOTE.md`](NOTE.md); the file list is [`FILES.md`](FILES.md).*

## The result

**Theorem.** Every finite unit-distance graph in the Euclidean plane with at most **18,132** vertices has a
proper colouring with six colours.

(A unit-distance graph: the vertices are points of the plane, two of them are adjacent when their distance is exactly 1.)

This is a finite case of the **Hadwiger–Nelson problem**, which asks for the chromatic number of the plane: the
least number of colours with which all points of the plane can be coloured so that no two points at distance 1
have the same colour. It is at most 7 and has been known since 2018 to be at least 5 [11]; a preprint of September 2026
with a Lean proof [8] shows that five colours do not suffice, so it is 6 or 7. If six colours do not suffice, then by
the de Bruijn–Erdős theorem (which uses the axiom of choice) some finite unit-distance graph needs seven; by the
theorem above such a graph has more than 18,132 vertices.

The proof combines

1. a periodic partial 6-colouring of the plane, `data/i2-16931.cert.json`: 12 polygonal tiles per period with
   rational corners; no two points of one colour are at distance exactly 1; the uncoloured part has density
   q0 = 217113033206852707823570117347257/3676027907734493559065647795524861952 ≈ 5.9061856617e-05 (1/q0 ≈ 16931.40);
2. 1,554 small convex *patches* inside its holes, each given one colour (`data/i2-16931.relaxed.json`). They
   lower the density of the points left uncoloured (the *blank* points) to q ≤ 5.2393358857e-05, at the price of a
   small probability p that a randomly placed unit segment has both ends of one colour (the *monochromatic
   probability*);
3. the elementary edge bound m ≤ M(n) = n (1 + √(8n − 7)) / 4 for unit-distance graphs (two unit circles meet in
   at most two points);
4. the averaging argument: if N q + M(N) p < 1, then for a graph with at most N vertices, moved by a random rigid
   motion, the expected number of vertices on blank points plus edges on two points of one colour is below 1; so
   some rigid motion puts no vertex on a blank point and no edge on two points of one colour.

The frame of item 4 (blank vertices plus monochromatic edges of a randomly placed colouring, counted with an upper
bound for the number of edges) is that of O'Neill, Kirkby, Astra and Fable [7]. Passing from a bound on
monochromatic edges to a bound on vertices by an edge count is the approach of Gwyn and Stavrianos [5] (who used
Erdős's bound [4], as [3] reports). What is ours is the colouring of convex patches inside the holes of a proper
partial colouring (item 2), and the combination with exact certificates. For the number of edges we use the
classical elementary count (item 3) and not the crossing-number edge ceiling of [7], so no outside theorem is used.

The inequality is checked in exact rational arithmetic by two programs that share no code:

- q ≤ 5.2393358857e-05 (an exact fraction, identical in both programs, here rounded up; see `expected/`);
- program 1: p ≤ 2.8868682665e-08 (its exact fraction, which it prints rounded to nearest; here one unit is added
  in the last digit), hence N = 18132;
- program 2: p ≤ 2.8514029730e-08 as printed by the program (its exact fraction rounded to nearest; a tighter bound),
  hence N = 18143.

**The claim is the smaller value, 18,132.**

**Conditional corollary (rests on a cited theorem that is not checked here).** With the bound of Ágoston and
Pálvölgyi [1] (at most 1.94 n^(4/3) unit distances among n points) in place of M(n), the same q and p give the
same statement for every unit-distance graph with at most 18,561 vertices (exact arithmetic; in Lean with
the cited bound as a hypothesis, `HN.Relaxed.vertex_bound_18561_of_AP`). This is a separate, conditional statement; the main
theorem above uses no cited fact.

The pattern alone (without patches) gives, by averaging, the same statement for every unit-distance graph with at
most 16,931 vertices. This weaker statement, and the existence of a periodic partial 6-colouring with
uncoloured density at most q0, are proved in **Lean 4** (`lean/`). The counting argument (edge bound, random placement, union bound, final arithmetic) is also proved in Lean 4 (`lean/HN/Relaxed/`, standard axioms only), from two hypotheses on the colouring: blank density at most q, monochromatic probability at most p. Lean does not check these two hypotheses for the concrete colouring: they follow from the sums of areas bounded by the two exact programs, by a step proved on paper in `NOTE.md`, Section 3 (inclusion–exclusion, Lemma B, the case analysis of Lemma C).

![the pattern](figures/i2-16931.png)

*The pattern: 12 tiles per period cell (dashed), six colours; enlarged: a slit-shaped hole, its tip, a small hole
(white: uncoloured; outlined: coloured patches).*

## What is claimed, how it is verified, what a reader must trust

1. **Claim:** the tiles of `data/i2-16931.cert.json` form a periodic partial 6-colouring with uncoloured density q0 = 217113033206852707823570117347257/3676027907734493559065647795524861952
   - *Verified by:* `tools/check_certificate.py` (exact, integers and fractions, standard library)
   - *A reader must trust:* Python's integer arithmetic and the program's 392 lines (its header lists the checks)

2. **Claim:** there is a periodic partial 6-colouring of the plane by six measurable sets with uncoloured density at most q0 (Lean does not state that the sets are the 12 polygons; its checker reads them from the certificate)
   - *Verified by:* Lean 4 + Mathlib (`lean/`), checker proved sound, run by `native_decide`
   - *A reader must trust:* the statement files `lean/HN/Statement.lean`, `lean/HN/Main.lean`; Lean's kernel and Mathlib; Lean's compiler on one Boolean evaluation (see `lean/README.md`)

3. **Claim:** every unit-distance graph with at most 16,931 vertices is 6-colourable
   - *Verified by:* Lean 4 (`HN.Main.unit_distance_graphs_le_16931`)
   - *A reader must trust:* as above

4. **Claim:** the patches give blank density ≤ q and monochromatic probability ≤ p, and N q + M(N) p < 1 for N = 18,132
   - *Verified by:* two exact programs that share no code, `tools/check_relaxed.py` and `tools/check_relaxed_2.py` (each header states its inequalities), which bound sums of areas of polygons, on top of `tools/check_certificate.py` for the tiles; and the proof in `NOTE.md`, Section 3, that these sums bound the two probabilities (the remark in (H3), Lemma B and the case analysis of Lemma C; on paper only, not in Lean)
   - *A reader must trust:* `tools/check_certificate.py`; either of the two programs (they agree on q exactly and both give N ≥ 18,132); that proof

5. **Claim:** if a periodic colouring has blank density ≤ q and monochromatic probability ≤ p with N q + M(N) p < 1, every unit-distance graph with at most N vertices is 6-colourable; and the inequality for N = 18,132 with these q, p
   - *Verified by:* Lean 4 (`lean/HN/Relaxed/`, `HN.Relaxed.vertex_bound_18132`), standard axioms only; also the proof in `NOTE.md`, Section 3
   - *A reader must trust:* the statements of `lean/HN/Relaxed/Explicit.lean` and `lean/HN/Relaxed/Numbers18132.lean`; Lean's kernel and Mathlib

6. **Claim:** every unit-distance graph with at most 18,132 vertices is 6-colourable
   - *Verified by:* items 4 and 5 together
   - *A reader must trust:* `tools/check_certificate.py` and the two exact programs for the computed bounds; the proof in `NOTE.md`, Section 3, for the step from these bounds to q and p; Lean (or that proof) for the rest

## How to check it again

Python 3 (3.9 or later), standard library only, from this folder. Run the programs as shown, without Python's `-O` option: the
two patch checkers make their checks with `assert` statements and stop if `-O` would switch them off. The certificate of the patches,
`data/i2-16931.relaxed.json`, is about 37 MB (plain JSON, not compressed). Run times were measured on a shared
4-core Linux machine, with one process where two are not named.

```
python3 tools/check_certificate.py data/i2-16931.cert.json
```
about 1 s; prints
`CERTIFIED uncoloured fraction = 217113033206852707823570117347257/3676027907734493559065647795524861952 (≈ 5.9061856617e-05), rho ≈ 16931.4013693143`.

```
python3 tools/check_relaxed.py data/i2-16931.cert.json data/i2-16931.relaxed.json
```
about 9 min; ends with
`VERIFIED (given that tools/check_certificate.py certifies data/i2-16931.cert.json): every unit-distance graph with at most 18132 vertices is 6-colourable`.

```
python3 tools/check_relaxed_2.py data/i2-16931.cert.json data/i2-16931.relaxed.json --procs 2 --refine-pp 5 --refine-pt 1
```
about 8 min with two processes (`--procs 1` for one; the options choose its own
subdivision, see its header); prints `q = ...` (the same fraction) and ends with `N = 18143 (largest N with N q + M(N) p < 1, exact)`.

A quick example (a smaller set of 120 patches, `data/examples/i2-16931.all.relaxed.json`; less than a minute):

```
python3 tools/check_relaxed_2.py data/i2-16931.cert.json data/examples/i2-16931.all.relaxed.json --procs 2 --refine-pp 5 --refine-pt 1
```
ends with `N = 17491 (largest N with N q + M(N) p < 1, exact)`.

Controls (each a few seconds):

```
python3 tools/check_certificate.py data/controls/refuse-i2-16931-shrunk.cert.json   # must print FAILED: ...
python3 tools/check_certificate.py data/controls/pritikin-shrink1e-9.cert.json      # Pritikin's construction, our encoding: CERTIFIED, rho ≈ 6197.5
```

The complete outputs of these commands are in `expected/`. Consistency of this folder (hashes, and every number
in this README and in `NOTE.md` against `VALUES.json` and `expected/`): `python3 fill.py`. File hashes: `SHA256SUMS`.

Lean (leanprover/lean4:v4.34.1, Mathlib of the same version; about 3.3 GB of memory):

```
cd lean && lake exe cache get && lake build && lake build HN.Relaxed.Numbers18132 && bash scripts/print_axioms.sh
```

The build prints two `declaration uses 'sorry'` warnings from `HN/Statement.lean` (two auxiliary statements, S1 and
S2, that no theorem of this deposit uses; see `lean/README.md`) and a few deprecation warnings; the axioms printed
by the script show what each theorem depends on.

The build of our modules takes well under 15 minutes after the Mathlib download (the certificate module about
2.5 minutes). Expected axioms of `HN.Main.unit_distance_graphs_le_16931` and
`HN.Main.six_colouring_up_to_density`: `propext`, `Classical.choice`, `Quot.sound` and the one `native_decide`
axiom `HN.Certs.Cert_i2_16931_check._native.native_decide.ax_1_1`. Expected axioms of every theorem in
`lean/HN/Relaxed/` (among them `HN.Relaxed.vertex_bound_18132` and the conditional `HN.Relaxed.vertex_bound_18561_of_AP`,
whose cited bound is a hypothesis of the theorem): `propext`, `Classical.choice`, `Quot.sound` only.
Details: `lean/README.md`.

The picture: `python3 tools/draw_pattern.py data/i2-16931.cert.json data/i2-16931.relaxed.json figures/i2-16931.png` (needs matplotlib).

## What is NOT claimed

- **No record for the uncoloured density.** The pattern's density q0 ≈ 5.9061856617e-05 (1/q0 ≈ 16931.40) is
  **not** the best known: R. Chen's pattern [2] has 1/q0 ≈ 17005.04 and was public earlier. The two patterns have
  the same layout and the same holes up to a rigid motion (numerical comparison; the polygons differ); Chen's is
  better resolved and better converged. We found ours independently. Our own re-implementation of the linear
  program that Chen describes (Chen's program was not run), with the row-phase split 0.01082 instead of Chen's
  0.01074, gives 1/q0 ≈ 17005.12 (exact certificate, checked by our checker); that pattern is Chen's construction,
  derived from Chen's CC-BY-4.0 data, and is not included here.
- No optimality of anything: not of the pattern, not of the patches, not of N.
- Nothing about a colouring of the whole plane; the chromatic number of the plane is not addressed.
- Lean checks the pattern's certificate, the bound 16,931, and the counting argument for 18,132
  from the two numbers q and p; it does not check that the patches give these two numbers (the two exact programs
  and the proof in `NOTE.md`, Section 3, do).
- Nothing is claimed about graphs with more than 18,132 vertices, except the conditional corollary
  (18,561), which rests on the cited bound of [1].

## Prior work and credit

- D. Pritikin [10]: the averaging argument (a partial colouring with uncoloured density δ colours every
  unit-distance graph with fewer than 1/δ vertices), and the bound 6,197.
- J. Parts [9]: the layout this pattern descends from (his curved brick wall), and the bound 6,992.
- H. Gwyn and J. Stavrianos [5]: a colouring of the whole plane with k colours and a small probability of
  monochromatic unit pairs gives a lower bound for the number of edges of a unit-distance graph that is not
  k-colourable, and an edge count (Erdős's bound [4]) turns it into a lower bound for its number of vertices.
  A. de Grey and J. Parts [3] refined their estimates; our account of [5] follows [3].
- C. O'Neill, M. Kirkby, Astra and Fable [7]: 10,689 vertices; the frame we use: a periodic colouring with blank
  points and monochromatic unit pairs, placed at random, and the expected number of blank vertices plus
  monochromatic edges bounded with an upper bound for the number of edges (they use an edge ceiling from crossing
  numbers, cited facts, and add forest and recolouring credits). They took up the problem after the preprint [8]
  had excluded five colours.
- M. Moenius [6]: every unit-distance graph with at most 10,824 vertices or 330,103 edges is 6-colourable (its own
  description; not checked by us).
- R. Chen [2]: the same periodic pattern, earlier and with a better density (1/q0 ≈ 17005.04), and the earlier
  counting bounds 17,040 (no outside input) and 17,174 (with Theorem 2 of [7]). Chen's 17,174 uses the edge bound
  245,510 of [7] and may rise with a larger edge bound (such as that of [6]). Before this deposit, 17,174 was the
  largest bound we found in public sources (search of 20 December 2026).
- What is ours: coloured convex patches inside the holes of a proper partial colouring, and the combination with
  exact certificates. The elementary edge count is classical (Erdős [4]); we use it in place of the crossing-number
  ceiling of [7] so that no cited theorem is needed.
- P. Ágoston and D. Pálvölgyi [1]: the unit-distance bound used (cited, not checked) in the conditional corollary:
  Theorem 1 of the arXiv version, u(n) ≤ (29/4)^(1/3) n^(4/3) = 1.93… n^(4/3) for every n (the journal version
  was not read).
- Search: on 20 December 2026 we found no public bound above 17,174. Searched among others: Zenodo, arXiv, GitHub, the tables of contents of *Geombinatorics* up to volume XXXVI(2) (October 2026), the Polymath16 blog threads (comments up to 19 December 2026) and the website of [7]; not read: the Polymath16 wiki and one note in *Geombinatorics* XXXV(4) of which only the title was available.

### References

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

## How the work was done and checked

Claude (Anthropic) is a co-author: AI assistance was used in the research, the programming, the checking and the
writing. Every number in the theorems was accepted only from exact programs or Lean, and the vertex bound only
after a second program confirmed it. The two programs share no code. The second program's first version
(`tools/check_relaxed_2_slow.py`) was written from the specification alone; its fast version
(`tools/check_relaxed_2.py`), which gives the verdict, was written after its author had seen the first version of
the first program. So far the work has been re-checked only by independent AI sessions; it has not been peer
reviewed.

## Versions

This is a living repository: when a better bound is confirmed by both checkers, it is released here as a new
version. Every version is a tagged release; earlier versions stay available under their tags.

- **Version 1.0**, 20 December 2026, DOI [10.5281/zenodo.25459312](https://doi.org/10.5281/zenodo.25459312): every
  unit-distance graph with at most 18,132 vertices is 6-colourable (no cited theorem); 18,561 with the
  cited bound of Ágoston and Pálvölgyi.

## How to cite

Cite the version you used, with its number, because the bound changes from version to version:

> M. Wagner, with Claude (Anthropic), *Hadwiger–Nelson problem: Six colours suffice for every unit-distance graph in the
> plane with at most 18,132 vertices*, version 1.0, 20 December 2026. doi:10.5281/zenodo.25459312

Every version is deposited at Zenodo under its own DOI; the Zenodo record lists all versions. Machine-readable citation data is in [`CITATION.cff`](CITATION.cff).

## Licence

Texts, data and the figures: Creative Commons Attribution-ShareAlike 4.0 International (CC BY-SA 4.0). Programs and
the Lean project: GNU General Public License, version 3 (GPL-3.0). Both require that you name this work when you
pass it on or build on it, and that what you build on it stays under the same terms. Details and the full texts: [`LICENSE.md`](LICENSE.md),
`LICENSES/`.
