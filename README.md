# Exact Randomized Littlestone Dimension of Discrete Intervals $\mathrm{Int}_m$ (Daga–Ramu Conjecture 31)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving the exact closed-form randomized Littlestone dimension (minimax expected mistake bound of Filmus–Hanneke–Mehalel–Moran, COLT 2023) of discrete intervals $\mathrm{Int}_m$ on $\{1, \dots, m\}$ for all $m \ge 1$, resolving Conjecture 31 of Miit Daga and Swarna Priya Ramu ([arXiv:2611.28727](https://arxiv.org/abs/2611.28727)) under both conventions (with and without the empty interval, differing by exactly $2^{-m}$). Formalized directly from the finite game-tree minimax recurrence using pure rational arithmetic.

## Exported Theorems (`Challenge.lean`)

- `LittlestoneIntervals.minimaxVal_thresholds`
- `LittlestoneIntervals.minimaxVal_intervalsWithEmpty`
- `LittlestoneIntervals.minimaxVal_intervalsNonEmpty`
- `LittlestoneIntervals.intervals_calibration_five`
- `LittlestoneIntervals.closedForm_pow2_sub_one`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.
## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- M. Daga and S. P. Ramu, *How many mistakes does it take to learn an interval? Exact Littlestone dimensions of intervals and their unions*, [arXiv:2611.28727](https://arxiv.org/abs/2611.28727) (2026), Conjecture 31.
- Y. Filmus, S. Hanneke, I. Mehalel, and S. Moran, *Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension*, COLT 2023, PMLR **195**.

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
