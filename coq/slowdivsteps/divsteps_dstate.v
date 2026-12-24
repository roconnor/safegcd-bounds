From Coq Require Import ZArith Lia Bool.
From divsteps Require Import divsteps_def divstep.
Local Open Scope Z_scope.

Definition to_dstate (st : divsteps.State) : dstate :=
  (- divsteps.delta st, divsteps.f st, divsteps.g st).

Lemma dstate_ext (a b c x y z : Z) : a = x -> b = y -> c = z -> ((a, b), c) = ((x, y), z).
Proof. intros -> -> ->. reflexivity. Qed.

Lemma to_dstate_step st :
  to_dstate (divsteps.step st) = edivstep (to_dstate st).
Proof.
  destruct st as [delta f g d e M].
  unfold to_dstate, divsteps.step, edivstep, INC.
  cbn -[Z.ltb Z.add Z.sub Z.opp].
  rewrite Zmod_even.
  destruct (Z.even g) eqn:Hg.
  - assert (Ho : Z.odd g = false) by (rewrite Zodd_even_bool, Hg; reflexivity).
    rewrite Ho, andb_false_r, Z.mul_0_l, Z.add_0_r. cbn [divsteps.delta divsteps.f divsteps.g]. apply dstate_ext; ring.
  - assert (Ho : Z.odd g = true) by (rewrite <- Z.negb_even, Hg; reflexivity).
    rewrite Ho, andb_true_r. cbn [andb].
    destruct (0 <? delta) eqn:Hd.
    + assert (He : (- delta <? 0) = true) by (apply Z.ltb_lt; lia).
      rewrite He. cbn [divsteps.delta divsteps.f divsteps.g]. try rewrite Z.mul_1_l. apply dstate_ext; ring.
    + assert (He : (- delta <? 0) = false) by (apply Z.ltb_ge; lia).
      rewrite He. cbn [divsteps.delta divsteps.f divsteps.g]. try rewrite Z.mul_1_l. apply dstate_ext; ring.
Qed.

Lemma to_dstate_iter n st :
  to_dstate (Nat.iter n divsteps.step st) =
  Nat.iter n edivstep (to_dstate st).
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (to_dstate (divsteps.step (Nat.iter n divsteps.step st)) =
      edivstep (Nat.iter n edivstep (to_dstate st))).
    rewrite to_dstate_step, IH. reflexivity.
Qed.

Lemma to_dstate_init f g :
  to_dstate (divsteps.init f g) = (-1, f, g).
Proof. reflexivity. Qed.

Lemma dst_g_to_dstate st : dst_g (to_dstate st) = divsteps.g st.
Proof. reflexivity. Qed.
