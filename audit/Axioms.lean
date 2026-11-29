/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP36

/-!
# Axioms of the main results

Fails if any theorem of `Challenge.lean`, or the two steps of the argument, comes to depend on
anything beyond Lean's three standard axioms.
-/

/--
info: 'OQP36.posSemidef_or_nonneg_of_tensorPow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.posSemidef_or_nonneg_of_tensorPow

/--
info: 'OQP36.posSemidef_of_tensorPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.posSemidef_of_tensorPow

/-- info: 'OQP36.oqp_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.oqp_36

/--
info: 'OQP36.posSemidef_of_tensorPow_weak' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.posSemidef_of_tensorPow_weak

/-- info: 'OQP36.oqp_36_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.oqp_36_weak

/-- info: 'OQP36.exists_det_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.exists_det_neg

/-- info: 'OQP36.eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.eq_zero_of_ne
