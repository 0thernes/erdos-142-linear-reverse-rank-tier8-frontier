# Linear Reverse Analytic-to-Partition Rank for Trilinear Forms, Exact $r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_5)) = 25$, Tier-8 Rankin Sweep ($k=129..256$), 14 Paley–Sárközy Primes to $p=709$, All-Dimension Infinite Shannon Packing, Sherali–Adams Round-3 Separation, and Waiter–Client / Saturation / Hilbert Cube Thresholds in Zero-Mathlib Lean 4

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Web:** [0thernes.art](https://0thernes.art) · **Email:** `0_0@0thernes.art`  
**Toolchain:** Lean 4 `v4.36.0` · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true`  
**Licenses:** Code (`Apache-2.0`, see `LICENSE`), Manuscripts & Docs (`CC-BY-4.0`, see `LICENSE-DOCS`)

> **Epistemic Status:** **Not peer reviewed.** Formalized and audited with AI assistance under transparent disclosure. **Erdős Problem #142 (\$10,000) remains OPEN** — this repository establishes unconditional zero-Mathlib machine-checked theorems across seven surrounding frontiers.

---

## Seven Machine-Checked Frontier Pillars

| Pillar | Lean Module(s) | Key Machine-Checked Results | Epistemic Class |
|---|---|---|---|
| **P1** | `LinearFrontier/P1LinearReverseRank3Tensor.lean` | Bilateral Lovett (2019) + Lampert (2025) equivalence for all 3-tensors over all prime fields $\mathbb{F}_p$ ($p \ge 2$): $\mathrm{sliceRank}(T) \le 9r+8$ ($p \ge 3$) and $\le 9r+16$ ($p = 2$), zero logarithmic loss. | E (Zero-Mathlib Formalization) |
| **P2A** | `LinearFrontier/P2aNonAbelianInfiniteAndGroups30.lean` | Six infinite non-abelian/cyclic laws (`r3_odd_cyclic_strict_half`, `dihedral_prog3ap_doubling`, `dicyclic_prog3ap_exact_all_m`, all-$m$ equational $D_{2m}$ & $\mathrm{Dic}_{4m}$) + independent cross-verification of order 26–30 extremals (cf. `0TH-2026-088`). | B / E |
| **P2B** | `LinearFrontier/P2bHeisenbergF5Exact25.lean` | **World-first exact** $r_3^{\mathrm{prog}}(\mathrm{Heis}_3(\mathbb{F}_5)) = 25$ ($|G| = 125$): explicit 25-point quadratic hypersurface witness + complete $\mathbb{F}_5^2$ capset orbit classification + 160-pair kernel refutation + empty-column double-counting kill-shot ($25 \le 20$). | B (New Theorem) |
| **P3** | `LinearFrontier/RatLog.lean`, `P3Tier8Rankin254Sweep.lean` | Exact closed-form Rankin baseline $\forall n \ge 2$; all **128 Tier-8 lengths $k=129..256$** strictly beat Rankin (1961) & O'Bryant (2011) (independently cross-verifying `0TH-2026-086` and bridging to `0TH-2026-089` for `510/510` consecutive lengths $k=3..512$); unconditional $> 86\times$ reduction in $C_k^n$ for all $n \ge 7$. | B / E |
| **P4** | `P4PaleyCore.lean`, `P4a`–`P4d` | All **14 consecutive Paley–Sárközy primes $557 \le p \le 709$** via proved-sound GMP `Nat`-div/pow2 + root-involution `scanSymPeel` (13 new primes $569..709$ + cross-verification of $p=557$ from `0TH-2026-089`, extending unbroken fleet coverage to **61 consecutive primes $p \le 709$**, shattering $p=600$ & $p=700$, and certifying world-first **$\omega(P_{613}) = 12$**). | B (New Exact Closures) |
| **P5** | `LinearFrontier/P5AllDimShannonInfiniteAndC101.lean` | All-even-dimension ($D = 2b, \forall b \ge 2$) all-scale ($n = 16j+1, \forall j \ge 1$) infinite Shannon packing $\alpha(C_n^{2b}) \ge j(4j)^{b-2}n^{b+1} > (4jn)^b$ + **7 $D=8$ records** $C_{69}, C_{73}, C_{77}, C_{85}, C_{89}, C_{93}, C_{101}$ (6 brand-new records disjoint from `0TH-2026-086`/`0TH-2026-089` plus cross-verification of $C_{85}$). | B (New Infinite Family + Records) |
| **P6** | `LinearFrontier/P6SheraliAdamsR3Separation.lean` | Unconditional all-$N$ pure 4-atom barrier $(1, 1/2, 1/6, 0, 0)$ achieving $N/2$; strict polytope separation $\mathrm{SA}_{R3} \subsetneq \mathrm{PureAtom}_4$ ($\forall N \ge 5$); 490-term exact integer dual proof $\mathrm{SA}_{R3}(17) \le 10350149/1250000 = 8.28011920 < 8.2863237 = \mathrm{SA}_{R2}(17)$; all-$N$ subadditivity $\limsup \mathrm{SA}_{R3}(N)/N \le 0.48706584 < 1/2$. | B / D (Separation + Dual Bound) |
| **P7** | `LinearFrontier/P7WaiterClientAllKSatAndHilbertCube.lean` | Complete all-$N$ both-convention Waiter–Client 3-AP classifications (`discard-odd` $\iff N \ge 8$; `take-odd` $\iff N \in \{5, 7\} \cup [8, \infty)$, strict non-monotonicity $5 \to 6$); unconditional all-$k \ge 3$ quadratic saturation $2N + (k-2)|A| \le k|A|^2$; exact double jump $s_3(16..19) = 4, 5, 6, 6$; quantitative Hilbert affine $d$-cube density $\forall d, N \ge 1$. | B / E |

---

## Independent Verification & Reproduction

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 targets (0 errors, 0 warnings, 0 sorry)
lake build LinearFrontier Challenge Solution VerifyAxioms

# 2. Audit axioms across all 75 exported theorems (strictly <= [propext, Classical.choice, Quot.sound])
lake env lean VerifyAxioms.lean

# 3. Independent C++ kernel replay from scratch
lake env leanchecker --fresh LinearFrontier
lake env leanchecker --fresh Solution

# 4. Independent AST zero-float Python 3 oracle + live Lean tamper rejection
python3 scripts/verify_linear_frontier.py --with-lean --tamper-test
```

## Palomar Audit & Artifacts
- `Challenge.lean` — Pure `Prop` specifications `C1`–`C7` (zero `sorry`, zero custom axioms).
- `Solution.lean` — Complete discharge `solve_C1`–`solve_C7`, `NonVacuity` witnesses across all pillars, and `AdversarialTests` refutations.
- `VerifyAxioms.lean` — Exhaustive `#print axioms` audit (75 declarations strictly within `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
- `STATEMENT_FIDELITY.md` & `CLAIMS.md` — Line-by-line fidelity mapping and epistemic ledger.
- `paper/main.tex` & `paper/refs.bib` — AMS-LaTeX monograph with live-verified DOIs (`dist/Donahue_2026_erdos142_linear_reverse_rank_tier8_frontier.pdf` and clean-room `dist/arxiv_submission.tar.gz`).
