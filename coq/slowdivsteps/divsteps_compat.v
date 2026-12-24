Require Import ZArith QArith Qpower Lqa Lra Field Psatz.
Require Export QExtra.

Lemma Nat_iter_add (A : Type) (f : A -> A) n m x :
  Nat.iter (n+m) f x = Nat.iter n f (Nat.iter m f x).
Proof. induction n; cbn; auto. f_equal. exact IHn. Qed.

Lemma Nat_iter_succ_r (A : Type) (f : A -> A) n x :
  Nat.iter (S n) f x = Nat.iter n f (f x).
Proof. induction n; cbn; auto. f_equal. exact IHn. Qed.

Lemma Qpower_0_r : forall q : Q, q^0 == 1.
Proof. reflexivity. Qed.

Lemma Qpower_1_r : forall q : Q, q^1 == q.
Proof. reflexivity. Qed.

Lemma Qpower_not_0 : forall (a : Q) (z : Z),
  ~ a == 0 -> ~ Qpower a z == 0.
Proof.
  intros a z H; destruct z.
  - discriminate.
  - apply Qpower_not_0_positive; assumption.
  - cbn. intros H1.
    pose proof Qmult_inv_r (Qpower_positive a p) as H2.
    specialize (H2 (Qpower_not_0_positive _ _ H)).
    rewrite H1, Qmult_0_r in H2.
    discriminate H2.
Qed.

Lemma Qpower_0_le : forall (p : Q) (n : Z), 0 <= p -> 0 <= p^n.
Proof. exact Qpower_pos. Qed.

Lemma Qpower_0_lt : forall (a : Q) (z : Z), 0 < a -> 0 < Qpower a z.
Proof.
  intros q z Hpos.
  pose proof Qpower_pos q z (Qlt_le_weak 0 q Hpos) as H1.
  pose proof Qpower_not_0 q z as H2.
  pose proof Qlt_not_eq 0 q Hpos as H3.
  specialize (H2 (Qnot_eq_sym _ _ H3)); clear H3.
  apply Qnot_eq_sym in H2.
  destruct (Qle_lt_or_eq _ _ H1) as [Hlt|Heq]; [exact Hlt|contradiction].
Qed.

Lemma Qpower_1_le_pos :
  forall (q : Q) (n : positive), (1<=q)%Q -> (1 <= q^(Z.pos n))%Q.
Proof.
  intros q n Hq.
  induction n.
  - cbn in *.
    apply Qmult_le_1_compat. 1:assumption.
    apply Qmult_le_1_compat; assumption.
  - cbn in *.
    apply Qmult_le_1_compat; assumption.
  - cbn; assumption.
Qed.

Lemma Qpower_1_le :
  forall (q : Q) (n : Z), (1<=q)%Q -> (0<=n)%Z -> (1 <= q^n)%Q.
Proof.
  intros q n Hq Hn.
  destruct n.
  - apply Qle_refl.
  - apply Qpower_1_le_pos; assumption.
  - discriminate (Z.le_lt_trans _ _ _ Hn (Pos2Z.neg_is_neg p)).
Qed.

Lemma Qpower_le_compat_l :
  forall (q : Q) (n m : Z), (n <= m)%Z -> (1<=q)%Q -> (q^n <= q^m)%Q.
Proof.
  intros q n m Hnm Hq.
  replace m with (n+(m-n))%Z by ring.
  rewrite Qpower_plus, <- Qmult_1_r, <- Qmult_assoc.
    2: { intros Habsurd. rewrite Habsurd in Hq. apply Hq. reflexivity. }
  rewrite Qmult_le_l, Qmult_1_l.
    2: { apply Qpower_0_lt. exact (Qlt_le_trans 0 1 q ltac:(reflexivity) Hq). }
  remember (m-n)%Z as k.
  apply Qpower_1_le.
  - exact Hq.
  - rewrite Heqk; apply Z.le_0_sub, Hnm.
Qed.
