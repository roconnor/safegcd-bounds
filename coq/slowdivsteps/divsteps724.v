From Coq Require Import ZArith NArith Lia.
From divsteps Require Import divsteps_def divstep cv_check divsteps_dstate divsteps724_compute.
Local Open Scope Z_scope.

Lemma divsteps724_zero : forall f g,
  Z.Odd f -> f <= 2^256 -> 0 <= g <= f ->
  divsteps.g (Nat.iter 724 divsteps.step (divsteps.init f g)) = 0.
Proof.
  intros f g Hf HM Hg.
  rewrite <- (dst_g_to_dstate (Nat.iter 724 divsteps.step (divsteps.init f g))).
  rewrite to_dstate_iter, to_dstate_init.
  apply (conv_ok_sound 16 724 256 ltac:(lia) conv_724).
  - apply Zodd_bool_iff, Zodd_equiv. exact Hf.
  - lia.
  - lia.
Qed.

Check divsteps724_zero.
Print Assumptions divsteps724_zero.

Theorem divsteps724_gcd : forall f g,
  Z.Odd f ->
  (f <= 2^256)%Z ->
  (0 <= g <= f)%Z ->
  Znumtheory.Zis_gcd f g
    (divsteps.f (N.iter 724 divsteps.step (divsteps.init f g))).
Proof.
  intros f g Hf HM Hg.
  rewrite N2Nat.inj_iter.
  apply (divsteps.gcd_spec _ (divsteps.init f g)).
  - cbn [divsteps.f]. exact Hf.
  - apply divsteps724_zero; assumption.
Qed.

Check divsteps724_gcd.
Print Assumptions divsteps724_gcd.

Theorem divsteps724_inverse : forall f g,
  Z.Odd f ->
  (f <= 2^256)%Z ->
  (0 <= g <= f)%Z ->
  Znumtheory.rel_prime f g ->
  let st := N.iter 724 divsteps.step (divsteps.init f g) in
  Z.abs (divsteps.f st) = 1%Z /\
   eqm f ((divsteps.d st * divsteps.f st) * g) 1.
Proof.
  intros f g Hf HM Hg Hprime st'.
  unfold st'; clear st'.
  rewrite N2Nat.inj_iter.
  apply divsteps.modulo_spec.
  - cbn [divsteps.modulus divsteps.f]. exact Hf.
  - cbn [divsteps.f]. exact Hf.
  - apply divsteps.modulo_init.
  - exact Hprime.
  - apply divsteps724_zero; assumption.
Qed.

Check divsteps724_inverse.
Print Assumptions divsteps724_inverse.

Theorem divsteps724_prime_inverse : forall f g,
  Z.Odd f ->
  Znumtheory.prime f ->
  (g < f <= 2^256)%Z ->
  let st := N.iter 724 divsteps.step (divsteps.init f g) in
  (g = 0 -> divsteps.d st = 0)%Z /\
  (0 < g -> Z.abs (divsteps.f st) = 1 /\
            eqm f ((divsteps.d st * divsteps.f st) * g) 1)%Z.
Proof.
  intros f g Hf Hprime HM st'.
  split.
  - intros Hg.
    rewrite Hg in *.
    unfold st'.
    rewrite N2Nat.inj_iter, divsteps.d_zero_spec; rewrite Hg; reflexivity.
  - intros Hg.
    eapply divsteps724_inverse; eauto with *.
    apply Znumtheory.prime_rel_prime; auto.
    intros Hfg.
    apply Z.divide_pos_le in Hfg; auto with *.
Qed.

Check divsteps724_prime_inverse.
Print Assumptions divsteps724_prime_inverse.
