Require Import List ZArith QArith Qpower Lqa Lra Field Psatz.
Require Import divsteps_def divsteps_cert divsteps_data.
Require Import divsteps_instances divsteps_lattice divsteps_iteration.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Definition dr : Q := 1.

Lemma dr_C : dr*(131072#213981) == C.
Proof. vm_compute. reflexivity. Qed.

Lemma u_pos : forall M, (0 < M)%Z -> 0 < inject_Z M*(131072#213981).
Proof.
  intros M HM. apply Qmult_lt_0_compat.
  - apply inject_Z_pos. exact HM.
  - vm_compute. reflexivity.
Qed.

Lemma Q_div_le : forall a b d, 0 < d -> a <= b -> a/d <= b/d.
Proof.
  intros a b d Hd Hab. apply (proj1 (Qmult_le_r _ _ _ Hd)).
  assert (E1 : a/d*d == a) by (field; apply Qnot_eq_sym,Qlt_not_eq; exact Hd).
  assert (E2 : b/d*d == b) by (field; apply Qnot_eq_sym,Qlt_not_eq; exact Hd).
  rewrite E1,E2. exact Hab.
Qed.

Lemma initial_hull_of_bounds : forall f g M,
  (0 < M)%Z -> (0 <= g <= f)%Z -> (f <= M)%Z ->
  hull initial_hull (inject_Z f/inject_Z M) (inject_Z g/inject_Z M).
Proof.
  intros f g M HM [Hg0 Hgf] HfM.
  assert (HMQ : 0 < inject_Z M) by (apply inject_Z_pos; exact HM).
  assert (Hg0Q : 0 <= inject_Z g).
  { change (inject_Z 0 <= inject_Z g). rewrite <- Zle_Qle. exact Hg0. }
  assert (HgfQ : inject_Z g <= inject_Z f).
  { change (inject_Z g <= inject_Z f). rewrite <- Zle_Qle. exact Hgf. }
  assert (HfMQ : inject_Z f <= inject_Z M).
  { change (inject_Z f <= inject_Z M). rewrite <- Zle_Qle. exact HfM. }
  assert (Hdiv0 : 0 <= inject_Z g/inject_Z M).
  { assert (H := Q_div_le 0 (inject_Z g) (inject_Z M) HMQ Hg0Q).
    assert (E : 0/inject_Z M == 0) by (unfold Qdiv; ring).
    rewrite E in H. exact H. }
  assert (Hdivgf : inject_Z g/inject_Z M <= inject_Z f/inject_Z M).
  { apply Q_div_le; assumption. }
  assert (Hdiv1 : inject_Z f/inject_Z M <= 1).
  { apply Qle_shift_div_r; [exact HMQ|].
    assert (E : 1*inject_Z M == inject_Z M) by ring.
    rewrite E. exact HfMQ. }
  unfold initial_hull,hull,satisfies.
  apply Forall_cons; [unfold inject_Z in *; cbn; lra|].
  apply Forall_cons; [unfold inject_Z in *; cbn; lra|].
  apply Forall_cons; [unfold inject_Z in *; cbn; lra|].
  apply Forall_nil.
Qed.

Lemma initial_H1_scaled : forall f g M,
  (0 < M)%Z -> (0 <= g <= f)%Z -> (f <= M)%Z ->
  hull H1
    (inject_Z f/(inject_Z M*(131072#213981)))
    (inject_Z g/(inject_Z M*(131072#213981))).
Proof.
  intros f g M HM Hgf HfM.
  pose proof (initial_sound _ _ (initial_hull_of_bounds f g M HM Hgf HfM)) as H.
  assert (HMQ : 0 < inject_Z M) by (apply inject_Z_pos; exact HM).
  assert (HrQ : 0 < (131072#213981)) by (vm_compute; reflexivity).
  assert (HMnz : ~ inject_Z M == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact HMQ).
  assert (Hrnz : ~ (131072#213981) == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact HrQ).
  eapply hull_proper; [| |exact H]; field; repeat split; assumption.
Qed.

Lemma zero_iter : forall n st, divsteps.g st = 0%Z ->
  divsteps.g (Nat.iter n divsteps.step st) = 0%Z.
Proof.
  induction n as [|n IH]; intros st Hz; [exact Hz|].
  simpl. apply divsteps.zero_step. apply IH. exact Hz.
Qed.

Lemma bounded_zero_dec : forall f g n,
  {k : nat | (k <= n)%nat /\
    divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) = 0%Z} +
  {forall k, (k <= n)%nat ->
    divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) <> 0%Z}.
Proof.
  intros f g n. induction n as [|n IH].
  - destruct (Z.eq_dec g 0) as [Hz|Hz].
    + left. exists 0%nat. simpl. split; [lia|exact Hz].
    + right. intros k Hk. assert (k = 0)%nat by lia. subst k. exact Hz.
  - destruct IH as [[k [Hk Hz]]|Hnz].
    + left. exists k. split; [lia|exact Hz].
    + destruct (Z.eq_dec
        (divsteps.g (Nat.iter (S n) divsteps.step (divsteps.init f g))) 0)
        as [Hz|Hz].
      * left. exists (S n). split; [lia|exact Hz].
      * right. intros k Hk. destruct (Nat.eq_dec k (S n)) as [->|Hne]; [exact Hz|].
        apply Hnz. lia.
Qed.

Lemma zero_extend : forall k n f g, (k <= n)%nat ->
  divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) = 0%Z ->
  divsteps.g (Nat.iter n divsteps.step (divsteps.init f g)) = 0%Z.
Proof.
  intros k n f g Hk Hz. replace n with ((n-k)+k)%nat by lia.
  rewrite Nat_iter_add. apply zero_iter. exact Hz.
Qed.

Lemma divsteps_terminates : forall f g M n,
  Z.Odd f -> (0 < M)%Z -> (0 <= g <= f)%Z -> (f <= M)%Z ->
  (inject_Z M*s^(Z.of_nat n) < dr)%Q ->
  divsteps.g (Nat.iter n divsteps.step (divsteps.init f g)) = 0%Z.
Proof.
  intros f g M n Hodd HM Hgf HfM Hbound.
  destruct (bounded_zero_dec f g n) as [[k [Hk Hz]]|Hnz].
  - eapply zero_extend; [exact Hk|exact Hz].
  - pose proof (iteration_size_bound_simplified n f g
      (inject_Z M*(131072#213981)) (u_pos M HM) Hodd
      (initial_H1_scaled f g M HM Hgf HfM) Hnz) as Hlt.
    assert (Hr : 0 < (131072#213981)) by (vm_compute; reflexivity).
    assert (Hmul := Qmult_lt_compat_r _ _ _ C_pos Hbound).
    assert (E : (inject_Z M*s^(Z.of_nat n))*(131072#213981) ==
      (inject_Z M*(131072#213981))*s^(Z.of_nat n)) by ring.
    rewrite E,dr_C in Hmul. exfalso.
    apply (Qlt_irrefl C). eapply Qle_lt_trans; [exact Hlt|exact Hmul].
Qed.

Lemma divsteps_gcd : forall f g M n,
  Z.Odd f -> (0 < M)%Z -> (0 <= g <= f)%Z -> (f <= M)%Z ->
  (inject_Z M*s^(Z.of_nat n) < dr)%Q ->
  divsteps.g (Nat.iter n divsteps.step (divsteps.init f g)) = 0%Z /\
  Z.abs (divsteps.f (Nat.iter n divsteps.step (divsteps.init f g))) = Z.gcd f g.
Proof.
  intros f g M n Hodd HM Hgf HfM Hbound.
  assert (Hz := divsteps_terminates f g M n Hodd HM Hgf HfM Hbound).
  split; [exact Hz|].
  assert (Hfi : Z.Odd (divsteps.f (divsteps.init f g))) by (cbn [divsteps.f]; exact Hodd).
  pose proof (divsteps.gcd_spec n (divsteps.init f g) Hfi Hz) as Hgcd.
  cbn [divsteps.f divsteps.g] in Hgcd.
  destruct (Znumtheory.Zis_gcd_uniqueness_apart_sign _ _ _ _ Hgcd
    (Znumtheory.Zgcd_is_gcd f g)) as [E|E].
  - rewrite E,Z.abs_eq; [reflexivity|apply Z.gcd_nonneg].
  - rewrite E,Z.abs_opp,Z.abs_eq; [reflexivity|apply Z.gcd_nonneg].
Qed.
