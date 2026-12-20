# The files of this deposit

This folder is built from an explicit list; nothing else from the development repository is in it, and
it carries no history. "Copied" means byte-identical to the file that was checked during the
work; "copied, header edited" means that only comment or docstring lines naming internal folders or
people were changed (listed below); "copied, header edited, input tests added" means in addition that the
tests of the input added on 20 December 2026 after review (every patch convex in full, its corners distinct, all
colours in 0..5) and a refusal to run under Python's `-O` option, which would switch the checks off, were
inserted, with no other change of code; the programs were then run again in full and gave
the same results (`expected/`). The hash of every file except `SHA256SUMS` itself is in `SHA256SUMS`;
`VALUES.json` repeats the hashes of the data, the programs, the Lean files and the fixed texts (not of
`README.md`, `NOTE.md`, `lean/README.md`, the files of `expected/`, `SHA256SUMS` and itself).

## Texts and bookkeeping

- `README.md`: written for this deposit; numbers filled in from `VALUES.json`
- `NOTE.md`: the research note, written for this deposit; numbers filled in from `VALUES.json`
- `NOTE.pdf`: the same note as a PDF, generated from `NOTE.md` (Markdown to HTML with MathML, printed by a
  browser); if the two ever differ, `NOTE.md` is the reference
- `FILES.md`: this list
- `FORMATS.md`: the two file formats and what a checker must establish (the specification from which the first
  version of checker 2, `tools/check_relaxed_2_slow.py`, was written; rewritten without internal references)
- `LICENSE.md`: which licence covers which files (CC BY-SA 4.0 for texts, data and figures; GPL-3.0 for
  programs and the Lean project)
- `LICENSES/CC-BY-SA-4.0.txt`, `LICENSES/GPL-3.0-only.txt`: the two licence texts, unchanged, as distributed
  in the SPDX licence list
- `CITATION.cff`: how to cite this deposit
- `VALUES.json`: the numbers of the result (N, q0, q, p of both programs, run times) and the SHA-256 of the
  files named in the first paragraph; the one place the texts take their numbers from
- `fill.py`: consistency check: hashes, the outputs in `expected/` against `VALUES.json`, every number in
  `README.md` and `NOTE.md` against `VALUES.json`
- `SHA256SUMS`: hashes of all files (`sha256sum -c SHA256SUMS`)

## Data

- `data/i2-16931.cert.json`: the exact certificate of the pattern (format `hn-certificate-1`), copied
- `data/i2-16931.json`: the floating-point pattern the certificate was rounded from (format `hn-pattern-1`);
  copied except its `meta` block, which was inherited from the starting point of the optimisation, described
  another pattern, and is replaced by a one-line description. Not used by any check.
- `data/i2-16931.relaxed.json`: the patches and their direction intervals (format `hn-relaxed-1`; 1,554
  patches; about 37 MB, shipped uncompressed, well below the usual repository file limits), copied byte for
  byte. Its keys `pattern` and `certificate` name the two files under their development names; they are
  informative and read by no program.
- `data/examples/i2-16931.all.relaxed.json`: a smaller, earlier certificate of patches (120 triangles) on the
  same pattern, a quick example; copied
- `data/controls/refuse-i2-16931-shrunk.cert.json`: control: the certificate with its lattice shrunk; must be
  refused (copied)
- `data/controls/pritikin-shrink1e-9.cert.json`: control: our rational encoding of Pritikin's (1998)
  construction, tiles shrunk by 1e-9 (copied)
- `data/controls/parts-record-eps1e-09-n16.cert.json`: control: our polygonal encoding of Parts's (2020)
  construction (copied); source of `lean/HN/Certs/Cert_parts_n16.lean`
- `data/controls/hex7-0.45.cert.json`: control: the hexagonal 7-colouring (copied); source of
  `lean/HN/Certs/Cert_hex7.lean`
- `expected/*.out`, `expected/times.json`: the outputs and run times of the README's Python commands, run in a
  fresh copy of this folder
- `figures/i2-16931.png`: drawn by `tools/draw_pattern.py` from the two data files
- `figures/i2-16931-2x2.png`: the same four panels in two rows (Figure 1 of `NOTE.md`); drawn by
  `tools/draw_pattern.py --cols 2` from the two data files

## Programs

- `tools/check_certificate.py`: the exact certificate checker; copied, header edited (one line: "imports
  nothing from hn/" → "imports nothing from the optimiser")
- `tools/check_relaxed.py`: exact checker 1 of the vertex bound (its third version); copied, header edited, input tests added
  (author line removed; references to its internal predecessors' file names rewritten)
- `tools/check_relaxed_2.py`: exact checker 2 (fast version, integer arithmetic), the one that gives the
  verdict; it shares no code with checker 1 and was written after its author had seen the first version of
  checker 1; copied, header edited, input tests added (author line; file names)
- `tools/check_relaxed_2_slow.py`: the first version of checker 2, written from the specification alone, whose
  header lists the inequalities I1–I7 that the fast version keeps; copied, header edited, input tests added (author line, the
  specification's file name → `FORMATS.md`)
- `tools/draw_pattern.py`: the picture (matplotlib); written for this deposit

## Lean project (`lean/`)

- `lean-toolchain`, `lake-manifest.json`: copied (Lean v4.34.1, Mathlib v4.34.1 pinned)
- `lakefile.toml`: copied, header comment rewritten
- `HN.lean`: written for this deposit: imports only the modules below
- `HN/Statement.lean`: the definitions; copied, byte-identical to the frozen statement of the development
- `HN/Certificate.lean`, `Geometry.lean`, `Reach.lean`, `Area.lean`, `Soundness.lean`, `Corollary.lean`: the
  checker, its soundness proof, the averaging corollary; copied
- `HN/Published.lean`: copied, comments and docstrings edited (internal file paths → paths of this deposit;
  "record" → "the pattern"/"bounds"; a reference to another project's theorem name → its authors)
- `HN/Main.lean`: the main theorems; copied, comments and docstrings edited ("record" → "result"/"pattern";
  reference to `lean/README.md`)
- `HN/Certs/Cert_i2_16931.lean`: the certificate as Lean data, generated from `data/i2-16931.cert.json` by
  `scripts/cert_to_lean.py`; copied
- `HN/Certs/Cert_pritikin.lean`, `Cert_parts_n16.lean`, `Cert_hex7.lean`, `Refuse_i2_16931_shrunk.lean`:
  controls, generated the same way; copied
- `HN/Relaxed/EdgeBound.lean`, `Counting.lean`, `Placement.lean`, `Explicit.lean`, `Numbers.lean`,
  `Numbers18132.lean`: the counting argument in Lean (edge bound, union bound, random placement, the final
  arithmetic for the example and for this deposit's certificate, and the conditional bound with a cited edge
  bound as hypothesis); copied, comments edited (internal file names → names of this deposit). Built
  separately: `lake build HN.Relaxed.Numbers18132`
- `scripts/cert_to_lean.py`: copied
- `scripts/print_axioms.sh`: rewritten for the theorems of this deposit
- `README.md`: written for this deposit
- `.gitignore`: ignores `.lake/`

No edit touches Lean code: only text inside comments and docstrings. The Lean project of exactly this folder was
built once in a clean copy (`lake build HN HN.Relaxed.Numbers18132`) and `scripts/print_axioms.sh` gave the axioms
stated in `lean/README.md`.

## Left out, and why

- The development repository's working folders, journals, notes, boards, briefs, logs and its history: internal.
- The optimiser and its kernel, the generator of the patches, the search programs: not needed to check any
  claim (every claim is checked from the data by the programs above); internal paths throughout.
- Other certified stages of the pattern and of the patches (named in NOTE.md's ladder), a true-arc variant,
  other patterns: not used by the claims.
- The certificate from our own re-implementation of the linear program that R. Chen describes, with the split
  0.01082 (1/q0 ≈ 17005.12): stated in README and NOTE, not included, because it is Chen's construction
  derived from Chen's CC-BY-4.0 data.
- Lean modules not used by the main theorems (examples, other stages, kernel-only proofs of the controls,
  bridges to other projects' Lean code), and the build directory `.lake/`.
- Anything of other people: R. Chen's pattern, the release of O'Neill et al., Parts's and Pritikin's papers
  (cited only; the controls are our own encodings of the published constructions).
