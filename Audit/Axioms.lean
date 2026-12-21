/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

import Dockery.Final.Providers
import Dockery.ThmC.Theorem
import Dockery.Frozen.Theorems.thm2_1_i
import Dockery.Frozen.Theorems.thmC1d
import Dockery.Work.THMB.Final
import Dockery.Work.MIX.ThmAii
import Dockery.Frozen.Theorems.thmB
import Dockery.Frozen.Theorems.thmA_ii

/-!
# Axiom audit

Prints the axioms of the four sealed frozen theorems (Theorems A(i), A(ii), B and C) and of the
proved theorems they are sealed with. Expected output for each:
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Dockery.Proof.thm2_1_i_final
#print axioms Dockery.Proof.thmC1d_final
#print axioms Dockery.thm2_1_i
#print axioms Dockery.thmC1d
#print axioms Dockery.Proof.thmB_final
#print axioms Dockery.Proof.thmA_ii_final
#print axioms Dockery.thmB
#print axioms Dockery.thmA_ii
