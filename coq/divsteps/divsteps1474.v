Require Import ZArith NArith.
Require Import divsteps_def divsteps divsteps_power.

Lemma divsteps1474_zero : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  divsteps.g (Nat.iter 1474 divsteps.step (divsteps.init f g)) = 0%Z.
Proof.
  intros f g Hf HM Hg.
  refine (proj1 (divsteps_gcd_bits f g 521 1474 Hf Hg HM _)).
  apply Nat.leb_le.
  vm_compute. reflexivity.
Qed.

Theorem divsteps1474_gcd : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  Znumtheory.Zis_gcd f g
    (divsteps.f (N.iter 1474 divsteps.step (divsteps.init f g))).
Proof.
intros f g Hf HM Hg.
rewrite N2Nat.inj_iter.
apply (divsteps.gcd_spec _ (divsteps.init f g)).
- cbn [divsteps.f]. exact Hf.
- apply divsteps1474_zero; assumption.
Qed.

Check divsteps1474_gcd.
Print Assumptions divsteps1474_gcd.

Theorem divsteps1474_inverse : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  Znumtheory.rel_prime f g ->
  let st := N.iter 1474 divsteps.step (divsteps.init f g) in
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
- apply divsteps1474_zero; assumption.
Qed.

Check divsteps1474_inverse.
Print Assumptions divsteps1474_inverse.

Theorem divsteps1474_prime_inverse : forall f g,
  Z.Odd f ->
  Znumtheory.prime f ->
  (g < f <= 2^521)%Z ->
  let st := N.iter 1474 divsteps.step (divsteps.init f g) in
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
  eapply divsteps1474_inverse; eauto with *.
  apply Znumtheory.prime_rel_prime; auto.
  intros Hfg.
  apply Z.divide_pos_le in Hfg; auto with *.
Qed.

Check divsteps1474_prime_inverse.
Print Assumptions divsteps1474_prime_inverse.
