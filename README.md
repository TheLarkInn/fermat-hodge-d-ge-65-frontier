# Fermat Hodge Conjecture ($d \ge 65$) Upper Bounds, Repaired Primitive Conjecture 4.1', and Universal $q = r \cdot p$ Even-Sign $S_k$ Quadric Bundles

> **Status:** PUBLIC Research Archive · **[Interactive Paper Website](https://thelarkinn.github.io/fermat-hodge-d-ge-65-frontier/)** · **[Paper PDF](paper/PAPER_HODGE_D65_UPPER.pdf)** · **65 / 65** independently kernel-verified Lean 4.36.0 certificates (**29,473 verified lines**, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) · Sealed with an **RFC 3161 FreeTSA cryptographic timestamp** (`timestamps/`).

---

## 1. The Problem & Exact Aoki SNF Landscape ($d \le 330$)

For a smooth Fermat hypersurface $X_d^{2k} : x_0^d + x_1^d + \dots + x_{2k+1}^d = 0 \subset \mathbb{P}^{2k+1}$, Shioda (1979) and Aoki (1987, 2002) reduce the Hodge Conjecture for $X_d^{2k}$ to the finite-group character lattice $B_d / (K_d + D_d)$ governed by Aoki's primitive generator set $Q$. Building beyond the $d < 65$ threshold (`arXiv:2609.27301v2`), this repository formally proves exact structural reduction theorems, infinite constructive geometric families, and sharp closure obstructions across all $d \ge 65$.

![Fermat Hodge Conjecture Exact Aoki SNF Landscape](assets/01_fermat_problem_and_aoki_landscape.svg)

### Headline Lean 4.36.0 Kernel-Certified Results
- **Exact Auto-Closure Through $d \le 330$:** **`217 / 330` (65.8%)** of all Fermat degrees $d \le 330$ (`94/105`, `124/150`, `155/200`) auto-close unconditionally from $d < 65$ via exact Aoki Smith Normal Form (`HodgeD65Turn10–13Cert.lean`).
- **Zero 3-Prime Generators Exist in $Q$ — EVER:** Proved the Sinnott–Aoki even-subset parity identity $\sum_{2 \le k \le s,\, 2 \mid k} \binom{s}{k} = 2^{s-1} - 1$ unconditionally, proving **zero 3-prime elements of $Q$ exist for any $d \in \mathbb{N}$** (`HodgeD65Turn13Cert.lean`).
- **First $\omega(q) > 2$ Element Certified:** Proved unconditionally in Lean 4.36.0 that **$q = 420 = 4 \cdot 3 \cdot 5 \cdot 7 \in Q$** via $\Phi_{420,28}$, $w_{420}$, and `pairs60`/`pairs210`.

---

## 2. Proof Pipeline: All-Lifts Repaired Conjecture 4.1' ($\forall m \ge 1$) & Tower Collapse

![All-Lifts Repaired Conjecture 4.1' and Prime-Power Tower Collapse](assets/02_conjecture41_all_lifts_and_tower_collapse.svg)

- **From-Scratch Kubert Free-Basis + Aoki Exponent-2 (`HodgeD65Turn7Cert.lean`, 6,499 lines):** Formalizes the explicit $\mathbb{Z}$-basis of universal distribution relations on $(\mathbb{Z}/m\mathbb{Z})^\times$, proves every quotient class in $B_m / (D_m + K_m)$ has exponent dividing $2$, and establishes **100% unconditional all-lifts ($\forall m \ge 1$) closure of Repaired Primitive Conjecture 4.1'**.
- **Universal Prime-Power Tower Collapse & $\mathbb{N}$-Finiteness (`HodgeD65Turn8Cert.lean`, 8,548 lines):** Proves every prime-power tower collapses back onto its 4-squarefree base $q$, certifying unconditional $\mathbb{N}$-finiteness and reducing $q = 76$ from a 10-fold to a 4-fold.

---

## 3. Universal $q = r \cdot p$ Even-Sign $S_k$ Quadric Bundles vs. Certified Obstructions

We separate constructive geometric families cleanly from independently certified closure obstructions — **no open $d \ge 65$ Fermat degree is claimed closed without proof**.

![Universal q = r*p Quadric Bundles vs Certified Obstructions](assets/03_universal_rp_quadric_and_obstructions.svg)

- **Constructive Infinite Families (`HodgeD65Turn9–13Cert.lean`):** Proved the **Universal $q = r \cdot p$ Even-Sign $S_k$ Master Theorem** for all distinct primes $r, p \equiv 3 \pmod 4$ with $(r/p) = +1$ (covering **100% of all $3 \pmod 4$ prime pairs** via Quadratic Reciprocity, plus infinite $4p$ [$p \equiv 7 \pmod 8$] and $5p$ [$p \equiv 11, 19 \pmod{40}$] quadric-bundle families covering 25 open degrees in $[65, 330]$), alongside strictly-indecomposable Zero-MMP Class-C conic bundles (e.g., $q = 91, d = 182$ over $\mathbb{P}^3$ with explicit birational inverse and $\Delta = 4 \ne 0$).
- **Four Certified Closure Barriers (`HodgeD65Turn10–12Cert.lean`):** Proved (1) the Universal 4-Fold Conic-Bundle Obstruction ($\|v\|_1 \ge 7 > 6$ at $d = 6p$), (2) the Universal Minimal-Length Künneth / Lefschetz-$(1,1)$ Barrier, (3) Non-Conic 4-Fold & 6-Fold Coniveau Barriers ($q = 65, 68, 76$), and (4) the CM-Motive Dimension Wall ($\dim \ge 9 > 3$ on all 11 open degrees in $[65, 95]$, strictly outside Schoen 1988, Moonen–Zarhin 1999, and Ramon Marí 2008).

---

## 4. Repository Contents & Reproducible Verification

| Path | Description |
|---|---|
| `paper/PAPER_HODGE_D65_UPPER.pdf` | Publication-typeset PDF preprint with equations and vector diagrams |
| `docs/` | Interactive mathematical paper website (GitHub Pages) |
| `paper/PAPER_HODGE_D65_UPPER.md` | Full technical manuscript & 65/65 theorem ledger |
| `lean/HodgeD65Turn1Cert.lean` .. `lean/HodgeD65Turn13Cert.lean` | 13 standalone Lean 4.36.0 / Mathlib modules (**29,473 lines**, `0 sorry`, `0 native_decide`, standard axioms only) |
| `assets/*.svg` | Publication diagrams illustrating problem, proof pipeline, & obstructions |
| `timestamps/` | FreeTSA RFC 3161 cryptographic priority timestamp (`MANIFEST_SHA256.txt`, `.tsq`, `.tsr`, `cacert.pem`, `tsa.crt`) |
| `verify_all.sh` & `SHA256SUMS.txt` | Automated banned-token + Lean kernel check & full SHA-256 manifest |

```bash
# Verify SHA-256 checksums, RFC 3161 timestamp, and all 13 Lean 4.36.0 modules:
sha256sum -c SHA256SUMS.txt
openssl ts -verify -in timestamps/MANIFEST_SHA256.tsr -data timestamps/MANIFEST_SHA256.txt -CAfile timestamps/cacert.pem -untrusted timestamps/tsa.crt
bash verify_all.sh
```

---

## 5. Citation & References

See [`CITATION.cff`](CITATION.cff) or use the BibTeX entry below:

```bibtex
@misc{larkin2026fermathodged65,
  author       = {Sean Larkin},
  title        = {Fermat Hodge Conjecture ($d \ge 65$) Upper Bounds, Repaired Primitive Conjecture 4.1', and Universal $q = r \cdot p$ Even-Sign $S_k$ Quadric Bundles (Lean 4.36.0 Formalization)},
  year         = {2026},
  month        = dec,
  howpublished = {GitHub repository},
  url          = {https://github.com/TheLarkInn/fermat-hodge-d-ge-65-frontier}
}
```

### Literature References
1. Aoki, N. (1987). *Some new algebraic cycles on Fermat varieties*. J. Math. Soc. Japan, 39(3), 385–396.
2. Aoki, N. (2002). *Hodge cycles on CM abelian varieties of Fermat type*. Arithmetic and Geometry, 1–33.
3. Kubert, D. S. (1979). *The universal ordinary distribution*. Bull. Soc. Math. France, 107, 179–202.
4. Moonen, B., & Zarhin, Y. G. (1999). *Hodge classes on abelian varieties of low dimension*. Math. Ann., 315, 711–733.
5. Ramon Marí, J. J. (2008). *On the Hodge conjecture for products of certain surfaces*. Collect. Math., 59(1), 1–26.
6. Schoen, C. (1988). *Hodge classes on self-products of a variety with an automorphism*. Compositio Math., 65, 3–32.
7. Shioda, T. (1979). *The Hodge Conjecture for Fermat Varieties*. Math. Ann., 245, 175–184.
8. `arXiv:2609.27301v2` (2026). *Hodge Conjecture for Fermat Varieties of Degree $d < 65$*.
