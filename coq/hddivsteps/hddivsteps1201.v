Require Import ZArith NArith.
Require Import hddivsteps_def hddivsteps hddivsteps_power.

Lemma hddivsteps1201_zero : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  hddivsteps.g (Nat.iter 1201 hddivsteps.step (hddivsteps.init f g)) = 0%Z.
Proof.
  intros f g Hf HM Hg.
  refine (proj1 (hddivsteps_gcd_bits f g 521 1201 Hf Hg HM _)).
  apply Nat.leb_le.
  vm_compute. reflexivity.
Qed.

Theorem hddivsteps1201_gcd : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  Znumtheory.Zis_gcd f g
    (hddivsteps.f (N.iter 1201 hddivsteps.step (hddivsteps.init f g))).
Proof.
intros f g Hf HM Hg.
rewrite N2Nat.inj_iter.
apply (hddivsteps.gcd_spec _ (hddivsteps.init f g)).
- cbn [hddivsteps.f]. exact Hf.
- apply hddivsteps1201_zero; assumption.
Qed.

Check hddivsteps1201_gcd.
Print Assumptions hddivsteps1201_gcd.

Theorem hddivsteps1201_inverse : forall f g,
  Z.Odd f ->
  (f <= 2^521)%Z ->
  (0 <= g <= f)%Z ->
  Znumtheory.rel_prime f g ->
  let st := N.iter 1201 hddivsteps.step (hddivsteps.init f g) in
  Z.abs (hddivsteps.f st) = 1%Z /\
   eqm f ((hddivsteps.d st * hddivsteps.f st) * g) 1.
Proof.
intros f g Hf HM Hg Hprime st'.
unfold st'; clear st'.
rewrite N2Nat.inj_iter.
apply hddivsteps.modulo_spec.
- cbn [hddivsteps.modulus hddivsteps.f]. exact Hf.
- cbn [hddivsteps.f]. exact Hf.
- apply hddivsteps.modulo_init.
- exact Hprime.
- apply hddivsteps1201_zero; assumption.
Qed.

Check hddivsteps1201_inverse.
Print Assumptions hddivsteps1201_inverse.

Theorem hddivsteps1201_prime_inverse : forall f g,
  Z.Odd f ->
  Znumtheory.prime f ->
  (g < f <= 2^521)%Z ->
  let st := N.iter 1201 hddivsteps.step (hddivsteps.init f g) in
  (g = 0 -> hddivsteps.d st = 0)%Z /\
  (0 < g -> Z.abs (hddivsteps.f st) = 1 /\
            eqm f ((hddivsteps.d st * hddivsteps.f st) * g) 1)%Z.
Proof.
intros f g Hf Hprime HM st'.
split.
- intros Hg.
  rewrite Hg in *.
  unfold st'.
  rewrite N2Nat.inj_iter, hddivsteps.d_zero_spec; rewrite Hg; reflexivity.
- intros Hg.
  eapply hddivsteps1201_inverse; eauto with *.
  apply Znumtheory.prime_rel_prime; auto.
  intros Hfg.
  apply Z.divide_pos_le in Hfg; auto with *.
Qed.

Check hddivsteps1201_prime_inverse.
Print Assumptions hddivsteps1201_prime_inverse.
