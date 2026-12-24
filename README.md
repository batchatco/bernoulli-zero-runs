# Consecutive Zeros of Bernoulli, Genocchi, and Euler Numbers Modulo a Prime

[![Verify Lean 4 Proofs](https://github.com/batchatco/bernoulli-zero-runs/actions/workflows/verify.yml/badge.svg)](https://github.com/batchatco/bernoulli-zero-runs/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25615446.svg)](https://doi.org/10.5281/zenodo.25615446)

**Author:** Bradley Arthur Taylor (ORCID: [0009-0006-5164-4676](https://orcid.org/0009-0006-5164-4676))  
**Manuscript (v1.0.0):** [Zenodo Preprint v1.0.0 (DOI: 10.5281/zenodo.25615447)](https://zenodo.org/records/25615447) · [All versions (Concept DOI: 10.5281/zenodo.25615446)](https://doi.org/10.5281/zenodo.25615446) · [local PDF](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))  
**Lean 4 Formalization:** [`lean/MainBounds.lean`](lean/MainBounds.lean) · [`lean/AxiomAudit.lean`](lean/AxiomAudit.lean) · [`lean/SHA256SUMS`](lean/SHA256SUMS)

## Main Theorems

**Unconditional uniform bounds (Theorem 1).** For every prime $p \ge 5$, let $\delta_p = \delta_p(B)$ (resp. $\delta_p(E)$) be the least odd integer $k \in [3, p-2]$ such that $B_{p-k} \not\equiv 0 \pmod p$ (resp. $E_{p-k} \not\equiv 0 \pmod p$, with $\mathrm{sech} t = \sum_{j \ge 0} E_j t^j/j!$). Then

$$(\delta_p + 2)^2 \le 4p + 13, \qquad (\delta_p(E) + 2)^2 \le 8p + 9,$$

so $\delta_p \le \sqrt{4p+13} - 2$ and $\delta_p(E) \le \sqrt{8p+9} - 2$.

This answers the uniform power-saving question in [Seki (2024, Proposition 5 and Remark 3)](https://math.colgate.edu/~integers/y22/y22.pdf#page=11) (`arXiv:2310.06809`, Remark 5.7):

| Reference / Status | Uniform upper bound on $\delta_p$ |
| :--- | :--- |
| Seki (2024, Prop. 5, $p \ge 11$) | $\approx p/2$ |
| Seki's intermediate request (2024, Rem. 3) | $p^{1-\varepsilon}$ for some $\varepsilon > 0$ |
| **This work (2026)** | **$\sqrt{4p+13} - 2$** (hence $\delta_p \le p^{3/4}$ for all $p \ge 5$) |
| Seki's full Problem 4 (open) | Absolute constant $M$ for all $p \ge 5$ (Seki asks whether $\delta_p \le 5$ always holds) |

**Local consecutive zero runs (Theorem 2).** If $h \ge 1$ successive even values $A_{n-2h+2}, \dots, A_n$ vanish in $\mathbb{F}_p$ ($2h \le n \le p-1$, with $n \le p-3$ for $A = B$), then with $\varepsilon_h = h \bmod 2$:

$$h^2 + 5h + 2\varepsilon_h \le \begin{cases} n & A = G, \text{ or } A = B \text{ and } n \le p-3, \\ 2n + 2 & A = E. \end{cases}$$

**Endpoint sharpenings and applications (Corollary 3, Sections 4–5).**
- **Base-2 Wieferich primes:** With $w_p = \mathbf{1}_{p^2 \mid 2^{p-1}-1}$ and $h = (\delta_p - 3)/2$, $(\delta_p + 2 + 2w_p)^2 + 8\varepsilon_{h+w_p} \le 4p + 13 + 8w_p$.
- **Euler alternating congruence & $p \equiv 1 \pmod 4$ sharpening:** $E_m \equiv 2 \sum_{r=0}^{(p-3)/2} (-1)^r (2r+1)^m \pmod p$ for even $2 \le m \le p-1$; hence $E_{p-1} \equiv 1 - (-1)^{(p-1)/2} \pmod p$, and with $w = \mathbf{1}_{p \equiv 1 \pmod 4}$, $(\delta_p(E) + 2 + 2w)^2 \le 8p + 9 + 16w$.
- **Fixed-prime depth-two finite harmonic sums:** For every prime $p \ge 5$, there exists an odd weight $k \le \sqrt{4p+13} - 2$ with $\sum_{1 \le i < j < p} i^{-1} j^{1-k} \not\equiv 0 \pmod p$ (a fixed-prime result, distinct from nonvanishing in the Kaneko–Zagier ring $\mathcal{A}$).
- **Arbitrary intervals (Section 5, classical deduction outside Lean):** By von Staudt–Clausen, Adams' theorem, and Kummer's congruence, any run of consecutive even $m$ with $p \mid \mathrm{num}(B_m)$ has length at most $2\lfloor(\sqrt{4p+13}-5)/2\rfloor + 1$.

## Proof Overview

For even $j\ge2$, take $f(t)=\tanh(t/2)$ with $[t^{j-1}]f=-G_j/j!$ in the Genocchi case, or $f(t)=\mathrm{sech} t+\tanh t$ with $[t^j]f=E_j/j!$ in the Euler case. Write $f_i=[t^i]f$. Let $v$ be the last index before the run with $f_v\ne0$ modulo $p$ and the required parity (odd for Genocchi, even for Euler). The convolution identities give the following moments for every integer $j$ and odd $1\le l\le 2h-1$.

$$\sum_{x=0}^{v+l} (x - j)^u f_x f_{v+l-x} \equiv \begin{cases} 0 & 0 \le u \le l, \\ -2 v f_v B_{l+1} & u = l+1 \end{cases} \pmod p$$

Pairing shifted coefficient vectors $R_{d,r}(i) = i^r f_{v+d-i}$ and $S_{j,s}(i) = i^s f_{i+j}$ across grades $c = r - d$ and $c' = 1 + j - s$ produces a block-triangular matrix whose diagonal blocks are restrictions of the two Bernoulli Hankel blocks $C = (B_{2(a+b+1)})$ and $C^+ = (B_{2(a+b+2)})$, both invertible over $\mathbb{F}_p$ for $2h + 1 < p$. Counting the union of contributing coordinates $|\Omega| = (v+1)/2$ (case $G$) or $|\Omega| = v + h + 1$ (case $E$, retaining negative odd indices) yields Theorem 2.

## Formal Verification in Lean 4

The pure-Mathlib entry points in [`lean/MainBounds.lean`](lean/MainBounds.lean):
```lean
theorem Seki.seki_bernoulli_num_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      ¬ (p : ℤ) ∣ (bernoulli (p - k)).num

theorem Seki.bernoulli_num_run_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (n h : ℕ) (hn_ev : Even n) (h1 : 1 ≤ h) (h2h : 2 * h ≤ n) (hnp : n ≤ p - 3)
    (hrun : ∀ k < h, (p : ℤ) ∣ (bernoulli (n - 2 * k)).num) :
    h ^ 2 + 5 * h + 2 * (h % 2) ≤ n

theorem Seki.seki_bernoulli_wieferich_num_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (δ : ℕ) (hδ_odd : Odd δ) (hδ3 : 3 ≤ δ) (hδp : δ ≤ p - 2)
    (hzeros : ∀ k, Odd k → 3 ≤ k → k < δ → (p : ℤ) ∣ (bernoulli (p - k)).num) :
    let w := if p ^ 2 ∣ 2 ^ (p - 1) - 1 then 1 else 0
    let h := (δ - 3) / 2
    (δ + 2 + 2 * w) ^ 2 + 8 * ((h + w) % 2) ≤ 4 * p + 13 + 8 * w

theorem Seki.exists_nonzero_depth_two_harmonic_sum (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ k ≤ p - 2 ∧ (k + 2) ^ 2 ≤ 4 * p + 13 ∧
      (∑ j ∈ Finset.Ico 1 p, ∑ i ∈ Finset.Ico 1 j,
        (i : ZMod p)⁻¹ * (((j : ZMod p) ^ (k - 1))⁻¹)) ≠ 0
```
use **zero project definitions** in their signatures (relying solely on Mathlib's `Nat.Prime`, `bernoulli`, `Rat.num`, `ZMod`, and `Finset.Ico`), and together with the Genocchi and Euler theorems (`genocchi_run_bound`, `euler_run_bound`, `exists_eulerNumber_ne_zero`, `eulerNumber_even_mod_eq_alt_sum`, `eulerNumber_pred_mod`) are formally machine-checked in **Lean 4 (`v4.35.0`)** against a pinned Mathlib revision (`56a005855ea17e0b0958f73ec801ae140b0a1679`):

- **4 proof modules** in [`lean/`](lean/) (**130** source `lemma`/`theorem` statements):
  - [`Graded.lean`](lean/Graded.lean): Lemma 5 (`graded_pairing_run`), support reductions (`odd_slots`, `mixed_slots`), and endpoint square arithmetic (`terminal_square`).
  - [`BernoulliHankel.lean`](lean/BernoulliHankel.lean): $p$-integrality of $B_j$ ($j \le p-2$), $p B_{p-1} \equiv -1 \pmod p$, logarithm-free polynomial proof of Lemma 4, and invertibility of $C$ and $C^+$.
  - [`MomentIdentity.lean`](lean/MomentIdentity.lean): Genocchi and Euler definitions (with `eulerNumber_egf_mul_two_cosh` tying `eulerNumber` directly to Mathlib's `PowerSeries.exp`), base-2 Wieferich criterion, pole-free convolution identities in $\mathbb{Q}[X][[t]]$, and shifted moment identity (5).
  - [`MainBounds.lean`](lean/MainBounds.lean): Theorems 1–2, Corollary 3, alternating Euler congruence (6) for all positive even indices, modulo-$p$ periodicity and arbitrary-interval Euler runs (`eulerNumber_period_mod`, `euler_run_bound_all`), $p \equiv 1 \pmod 4$ sharpening, depth-two harmonic sum theorem (7), and pure-Mathlib wrappers.
- **Axiom audit ([`lean/AxiomAudit.lean`](lean/AxiomAudit.lean)):** Checks all **542 kernel declarations** across the 4 proof modules by defining module (including **517 theorem-kind constants**), verifies zero-definition-leakage `example` statements (including `eulerNumber_egf_mul_two_cosh` tying `eulerNumber` directly to Mathlib's `PowerSeries.exp`), rejects `unsafe` and `partial` declarations, enforces exact module and declaration counts, and rejects any axiom outside `[propext, Classical.choice, Quot.sound]`. Sources contain no `sorry`, `admit`, `native_decide`, `set_option`, or custom axioms.
- **Kernel replay:** `leanchecker --verbose` replays all 4 proof modules individually with the Lean kernel.
- **Independent computational checks ([`scripts/check.py`](scripts/check.py)):** Zero-dependency exact series inversion and alternating-sum checks for all primes $5 \le p \le 599$, diagonal block rank and signed binomial basis checks through $p = 73$, and adversarial boundary support tests through $h = 29$ (diffed byte-for-byte against [`scripts/check.txt`](scripts/check.txt)).

## Reproduce Locally

### 1. Standalone Lean 4 Build, Axiom Audit, Python Checks, and Kernel Replay

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain in [`lean-toolchain`](lean-toolchain)):

```bash
# Fetch prebuilt Mathlib oleans for the imported modules (smaller disk footprint)
mapfile -t imports < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' lean/*.lean | sort -u)
lake exe cache get "${imports[@]}"

# Verify SHA-256 checksums, run check.py, build all 4 modules, run AxiomAudit.lean, and replay with leanchecker
bash scripts/verify_lean.sh
```

*(If you already have a local prebuilt Mathlib `.lake/packages` directory for commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, you can run completely offline with `MATHLIB_PACKAGES_DIR=/path/to/.lake/packages bash scripts/verify_lean.sh`—relative paths are supported.)*

### 2. Rebuild the Manuscript PDF

```bash
# Via containerized TeX Live (podman)
make -C paper pdf
make -C paper clean

# Or with a local pdfLaTeX installation (with newpx fonts)
make -C paper local
make -C paper clean
```

## Citation

```bibtex
@misc{Taylor2026BernoulliZeroRuns,
  author       = {Taylor, Bradley Arthur},
  title        = {Consecutive zeros of Bernoulli, Genocchi, and Euler numbers modulo a prime},
  month        = dec,
  year         = 2026,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25615446},
  url          = {https://doi.org/10.5281/zenodo.25615446}
}
```

## Provenance and AI Disclosure

Bradley Arthur Taylor selected the research problem and publication scope, directed the investigation, reviewed the mathematical proofs, exposition, and literature citations, audited the Lean 4 formalization, and takes full responsibility for the mathematical correctness of this work. Large-language-model AI research and coding assistants were used extensively to explore proof strategies, refine the Euler and Wieferich arguments, formalize the Lean 4 modules, and assist in drafting and editing the manuscript. All main theorems of Sections 1–5 (except the classical Kummer/Adams arbitrary-interval deduction) are type-checked by the Lean 4 (`v4.35.0`) kernel across all 4 modules and verified by `leanchecker` and `AxiomAudit.lean`.

## License

- **Code, Lean 4 formalization, and scripts:** MIT License — see [`LICENSE`](LICENSE).
- **Manuscript (`paper/main.tex`, `paper/main.pdf`):** Creative Commons Attribution 4.0 International (CC BY 4.0) — see [`LICENSE-PAPERS.md`](LICENSE-PAPERS.md).
