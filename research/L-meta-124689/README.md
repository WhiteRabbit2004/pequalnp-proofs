# Partial bounds for L-meta-124689

For the 6-by-6 table `1894317730`, the minimum circuit size is between **11 and 16** gates. The model permits AND, OR and NOT gates of fan-in at most two, at most one NOT, twelve free input wires, and one selected row and column.

- `Bounds.lean` contains the lower-bound proof and a 16-gate upper-bound witness.
- `witness-16.json` contains the explicit circuit. It uses no NOT gates and agrees with all 36 promised inputs.

This is incomplete research: the exact minimum required by the value task has not been proved. It is not a completed desk submission.

## Validation

The generic search development, the lower bound of 11, its circuit-size corollary, and the upper bound of 16 were checked separately with Lean 4.36.0 using kernel evaluation. The standalone file is an exact concatenation of those checked sources with duplicate imports removed; the combined file has not been recompiled. The JSON witness was also replayed on all 36 promised inputs.

To check the standalone file from the repository root:

```sh
cd lean
lake env lean ../research/L-meta-124689/Bounds.lean
```

The lower-bound certificate is computationally expensive and can take tens of minutes to check. The sources were checked against this branch's repository base; this branch is a research snapshot.

## Source of the generic search proof

The auxiliary development is adapted from [V_meta_124688__k13.lean](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/V_meta_124688__k13.lean). The table, certificates and circuit witness here concern L-meta-124689. The exact-size question remains open in this snapshot.
