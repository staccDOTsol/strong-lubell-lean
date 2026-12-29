# Strong Lubell Conjecture (arXiv:2612.37543v1): Standalone Lean 4 Proof

Independent, zero-Mathlib Lean 4 (`v4.37.1`) proof and companion writeup resolving the Strong Conjecture (Conjecture 1.5) of Yuan Si, *Lubell Bounds and the Poset Ramsey Number of $(A \subsetneq B) \parallel C$* (`arXiv:2612.37543v1`, December 22, 2026; formalized as `Arxiv.«2612.37543».strong_lubell` in `google-deepmind/formal-conjectures#12705`).

## Authors
- Bryce Weiner (Information Physics Institute, ROR 05y04vm71, Gosport, UK)
- Jarett Dunn (Independent researcher, `@staccoverflow`)

*Disclosure:* Prepared with AI assistance; every Lean theorem was checked directly by the Lean `4.37.1` kernel (`0` errors, `0` warnings, `0` `sorry`) and every exact rational check was executed via Python `fractions.Fraction`.

## Prior Art and Independent Proof Notice
This proof was developed independently before reviewing the `#12705` thread comments. We gratefully acknowledge the public proofs already cited on `google-deepmind/formal-conjectures#12705`:
- `Matthew-Eucaristo/math-problems`
- `Infinilux/xiaoti-kuangzuo`
- `LyLyTM/lubellposet-lab` (exact finite census)
- `isitsolved/lean-receipts` (Mathlib Lean proof)
- `Foundation-0/math0#439` (Init-only Lean 4.37.1, 186 theorems, `propext` + `Quot.sound` without `Classical.choice`, plus classification above weight 1 and exact second value) and `Foundation-0/math0#449` (generalization to unions of `k >= 1` legal families)

## Main Result
For every integer `n >= 4` and every family `F` of nonempty proper subsets of `[n]` containing no three pairwise distinct sets `A, B, C` with `A proper_subset B`, `A || C`, `B || C`:

`lambda_n(F) = sum_{X in F} 1 / C(n, |X|) <= 1 + 1 / C(n, 2)`

attained sharply by `F_n^* = {{0}, {1}, {0, 1}} union {[n] \ {j} : 2 <= j < n}` (size `n + 1`).

In `StrongLubell.lean`, the statement uses exact pure-`Nat` denominator clearing by `C(n, 2) * n!` (equivalent over `Q`/`R` via `choose_mul_fact`):

`choose n 2 * sum_{X in F} (fact |X| * fact (n - |X|)) <= (choose n 2 + 1) * fact n`

This tightens Si's weak bound `1 + 1/(n+2)` from excess `Theta(n^-1)` to `Theta(n^-2)` (factor `n/2` tighter asymptotically; `8.64x` at `n = 20`) and deduces the weak bound as a corollary (`StrongLubell.weak_lubell_of_strong`).

## Verified Exports (`StrongLubell.lean`, 2,166 lines, zero Mathlib)
- `StrongLubell.strong_lubell_upper` (`[propext, Classical.choice, Quot.sound]`)
- `StrongLubell.extremal_isLegal` (`[propext, Classical.choice, Quot.sound]`)
- `StrongLubell.extremal_lubell` (`[propext, Classical.choice, Quot.sound]`)
- `StrongLubell.strong_lubell_exact` (`[propext, Classical.choice, Quot.sound]`)
- `StrongLubell.weak_lubell_of_strong` (`[propext, Classical.choice, Quot.sound]`)

## Reproduction
```bash
lean StrongLubell.lean
python3 verify_strong_lubell.py
tectonic paper_strong_lubell.tex
sha256sum -c SHA256SUMS.txt
```

## Exact Computational Cross-Check (`verify_strong_lubell_results.json`)
- Lemma 1: `4,950` cases (`4 <= n <= 30`)
- Lemma 2: `27,405` cases (`4 <= n <= 30`, min relative slack `9/145`)
- Lemma 3: `3,248` pairs (`2 <= s < 60`, `4 <= m < 60`)
- Extremal legality checked directly for `n = 4..8`, exact value for `n = 4..10`
- Exact `Fraction` weak-order DP matches `1 + 1 / C(n, 2)` for all `n = 4..20` (`1` optimal signature at `n = 4`, `2` at `n = 5..20`)

## Scope Notes
- Theorem 1.2 (uniqueness of extremizers up to permutation and complementation) is proved in prose in Section 4 of `paper_strong_lubell.pdf` and corroborated by the exact DP for `n = 4..20`; it is not yet formalized in Lean 4.
- The bundled `paper_strong_lubell.pdf` preserves the pre-publication archive snapshot (whose Limitations section notes no external submission had occurred at build time).

## Contents
- `StrongLubell.lean`: standalone Lean 4.37.1 proof (`2,166` lines)
- `verify_strong_lubell.py`: stdlib Python exact rational checker
- `verify_strong_lubell_results.json`: recorded checker output
- `paper_strong_lubell.tex` / `paper_strong_lubell.pdf`: 9-page JEMS-style manuscript
- `ems-journal-jems.sty`: unmodified JEMS style file
- `SHA256SUMS.txt`: SHA-256 digests
- `LICENSE`: MIT License
