import LTFixedRank.Tree.Decay.FieldDecay
import LTFixedRank.Tree.Termination.Separation
import LTFixedRank.Tree.Termination.Sep
import LTFixedRank.Tree.Termination.Assemble

/-!
# Termination, matching and field decay

Paper, Sections 6.5–6.6. After at most `q - 1` splits all nontrivial terminal groups have
diverging scaled distances; the marks match the true momenta, and with `v_i` the smallest true
momentum in the terminal group of `i` (`h ≤ v_i ≤ a_{σ i}`, comparable within a group):

* separation: `X = min_{i ≠ i'} min(v_i, v_{i'}) D_{ii'} ≥ c/γ`;
* `(fieldtail)`: `U(x) ≤ e^{-a(1 + min_i v_i |x - x_i|)/γ}` outside the tiny cores.

`TreeCore.sep` (`Tree/Termination/Sep.lean`) proves the separation from the tree core and
`(tinybudget)`; `tree_core` is in `Tree/Termination/Assemble.lean`; `(fieldtail)` is
`fieldtail_of_decay` (`Tree/Decay.lean`) with `shallow_field_decay` (Section 6.6). All enter
`exists_treeAccount` (`Tree/Export.lean`).
Proofs owned by milestone P22.
-/

