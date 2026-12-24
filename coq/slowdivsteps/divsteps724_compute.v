From Coq Require Import ZArith.
From divsteps Require Import cv_check.
Local Open Scope Z_scope.

Lemma conv_724 : conv_ok 16 724 256 = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

Check conv_724.
Print Assumptions conv_724.
