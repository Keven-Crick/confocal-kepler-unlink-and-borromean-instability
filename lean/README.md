# KeplerBorromeanCert

Lean 4.37.0, core library only (`Init`), no packages. 32 theorems, no `sorry`, no `axiom`, no `native_decide`.

## What Lean proves

- `inside_imp_lt`, `no_cyclic_nesting`, `no_borromean_pattern`: for ellipses with a common focus, lying inside at both common nodes forces the smaller semi-latus rectum. Nesting therefore has no cycle of any length.
- `unlinked_imp_nested`, `nested_iff_lt`, `latus_injective`: for pairs that are disjoint at the nodes and have linking count zero, nesting is the strict order of the semi-latera recta.
- `shrink_keeps_inside`: the shrinking inequality used in the unlinking argument.
- `cyclic_limit_is_tangent`: a weak cyclic nesting forces equal semi-latera recta and common node points.
- `first_order_gaps_cancel`, `no_first_order_borromean`: the three first-order gaps of three orthogonal rings add up to zero.
- `trace_test`: a trace larger in absolute value than the number of multipliers puts one of them off the unit circle.
- `complete_square`, `disc_maxwell`, `stable_ring_turns_fast`, `mass_ratio_law`: algebra of the alternating mode of a ring.
- Controls: `common_centre_is_cyclic`, `linked_pair_exists`, `nested_family_exists`, `factor_nearly_sharp`.

## What Lean does not prove

Integers stand for rational data after clearing denominators. Curves, ambient isotopy, the argument with disjoint shells, link homotopy, Milnor's invariant, matrices and differential equations are not formalized. They are treated in the written proofs of the paper. The node data are hypotheses of the model; Lean does not derive them from curves.

## Build

```bash
lake --wfail build KeplerBorromeanCert Audit
lake env leanchecker --fresh KeplerBorromeanCert
```

The recorded builds on x86_64 and aarch64 are in `../repro/receipts/dual_isa_receipts.json`.
