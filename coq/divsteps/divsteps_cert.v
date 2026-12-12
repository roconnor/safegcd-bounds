Require Import List ZArith QArith Qpower Lqa Lra Field Psatz.
Require Export divsteps_compat.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Record Inequality := Ineq {
  si_a : Z;
  si_b : Z;
  si_c : Z
}.

Definition satisfies (i : Inequality) (x y : Q) : Prop :=
  inject_Z (si_a i) * x + inject_Z (si_b i) * y <= inject_Z (si_c i).

Definition hull (h : list Inequality) (x y : Q) : Prop :=
  Forall (fun i => satisfies i x y) h.

Record Certificate := Cert {
  sc_source1 : nat;
  sc_source2 : nat;
  sc_target : Inequality;
  sc_m : Z;
  sc_n : Z;
  sc_p : Z;
  sc_q : Z
}.

Record Matrix := Mat {
  sm00 : Q;
  sm01 : Q;
  sm10 : Q;
  sm11 : Q
}.

Definition s : Q := 205167 # 262144.

Definition transform (s : Q) (k : nat) (mat : Matrix) (x y : Q) : Q * Q :=
  let '(Mat m00 m01 m10 m11) := mat in
  ((m00*x+m01*y)/(s^(Z.of_nat k)),
   (m10*x+m11*y)/(s^(Z.of_nat k))).

Definition ineq_eqb (i j : Inequality) : bool :=
  Z.eqb (si_a i) (si_a j) && Z.eqb (si_b i) (si_b j) && Z.eqb (si_c i) (si_c j).

Lemma ineq_eqb_eq : forall i j, ineq_eqb i j = true <-> i = j.
Proof.
  intros [a b c] [a' b' c']; unfold ineq_eqb; cbn.
  rewrite !andb_true_iff, !Z.eqb_eq.
  split; intros H.
  - destruct H as [[-> ->] ->]. reflexivity.
  - injection H; intros; subst. auto.
Qed.

Fixpoint list_eqb {A : Type} (eqb : A -> A -> bool) (xs ys : list A) : bool :=
  match xs,ys with
  | [],[] => true
  | x::xs,y::ys => eqb x y && list_eqb eqb xs ys
  | _,_ => false
  end.

Lemma list_eqb_eq : forall {A} eqb,
  (forall x y : A, eqb x y = true <-> x = y) ->
  forall xs ys, list_eqb eqb xs ys = true <-> xs = ys.
Proof.
  intros A eqb Heqb xs; induction xs as [|x xs IH]; intros [|y ys]; cbn; try easy.
  rewrite andb_true_iff, Heqb, IH.
  split; intros H.
  - destruct H as [-> ->]. reflexivity.
  - injection H; intros; subst. auto.
Qed.

Definition check_certificate (s : Q) (k : nat) (mat : Matrix)
    (source : list Inequality) (c : Certificate) : bool :=
  let '(Mat m00 m01 m10 m11) := mat in
  match nth_error source (sc_source1 c), nth_error source (sc_source2 c) with
  | Some i1, Some i2 =>
      let t := sc_target c in
      let m := inject_Z (sc_m c) in
      let n := inject_Z (sc_n c) in
      let p := inject_Z (sc_p c) in
      let q := inject_Z (sc_q c) in
      (0 <=? sc_m c) && (0 <=? sc_n c) && (0 <=? sc_p c) && (0 <? sc_q c) &&
      Qeq_bool ((m*inject_Z(si_a i1)+n*inject_Z(si_a i2))*s^(Z.of_nat k))
        (q*(inject_Z(si_a t)*m00+inject_Z(si_b t)*m10)) &&
      Qeq_bool ((m*inject_Z(si_b i1)+n*inject_Z(si_b i2))*s^(Z.of_nat k))
        (q*(inject_Z(si_a t)*m01+inject_Z(si_b t)*m11)) &&
      Qeq_bool (m*inject_Z(si_c i1)+n*inject_Z(si_c i2)+p)
        (q*inject_Z(si_c t))
  | _,_ => false
  end.

Definition check_hull (s : Q) (k : nat) (mat : Matrix)
    (source target : list Inequality) (cs : list Certificate) : bool :=
  list_eqb ineq_eqb (map sc_target cs) target &&
  forallb (check_certificate s k mat source) cs.

Lemma certificate_sound : forall s k mat source c,
  0 < s ->
  check_certificate s k mat source c = true ->
  forall x y, hull source x y ->
  let '(x',y') := transform s k mat x y in
  satisfies (sc_target c) x' y'.
Proof.
  intros s k [m00 m01 m10 m11] source [j1 j2 [a b c] m n p q] Hs Hcheck x y Hsource.
  cbn in Hcheck |- *.
  destruct (nth_error source j1) as [i1|] eqn:Hi1; try discriminate.
  destruct (nth_error source j2) as [i2|] eqn:Hi2; try discriminate.
  repeat rewrite andb_true_iff in Hcheck.
  destruct Hcheck as [[[[[[Hm Hn] Hp] Hq] Heq1] Heq2] Heq3].
  apply Z.leb_le in Hm,Hn,Hp. apply Z.ltb_lt in Hq.
  apply Qeq_bool_eq in Heq1,Heq2,Heq3.
  unfold hull in Hsource. rewrite Forall_forall in Hsource.
  assert (Hi1sat := Hsource i1 (nth_error_In _ _ Hi1)).
  assert (Hi2sat := Hsource i2 (nth_error_In _ _ Hi2)).
  clear Hsource.
  destruct i1 as [a1 b1 c1], i2 as [a2 b2 c2].
  cbn in Hi1sat,Hi2sat,Heq1,Heq2,Heq3 |- *.
  assert (HmQ : 0 <= inject_Z m) by (change (inject_Z 0 <= inject_Z m)%Q; rewrite <- Zle_Qle; exact Hm).
  assert (HnQ : 0 <= inject_Z n) by (change (inject_Z 0 <= inject_Z n)%Q; rewrite <- Zle_Qle; exact Hn).
  assert (HpQ : 0 <= inject_Z p) by (change (inject_Z 0 <= inject_Z p)%Q; rewrite <- Zle_Qle; exact Hp).
  assert (HqQ : 0 < inject_Z q) by (change (inject_Z 0 < inject_Z q)%Q; rewrite <- Zlt_Qlt; exact Hq).
  assert (Hpow : 0 < s ^ (Z.of_nat k)) by (apply Qpower_0_lt; exact Hs).
  apply (proj1 (Qmult_le_l _ _ _ HqQ)).
  assert (Heq : inject_Z q *
      (inject_Z a * ((m00*x+m01*y)/(s^(Z.of_nat k))) +
       inject_Z b * ((m10*x+m11*y)/(s^(Z.of_nat k)))) ==
      inject_Z m * (inject_Z a1*x+inject_Z b1*y) +
      inject_Z n * (inject_Z a2*x+inject_Z b2*y)).
  { assert (Hform : inject_Z q *
      (inject_Z a * ((m00*x+m01*y)/(s^(Z.of_nat k))) +
       inject_Z b * ((m10*x+m11*y)/(s^(Z.of_nat k)))) ==
      ((inject_Z q*(inject_Z a*m00+inject_Z b*m10))*x/(s^(Z.of_nat k)) +
       (inject_Z q*(inject_Z a*m01+inject_Z b*m11))*y/(s^(Z.of_nat k))))
      by (unfold Qdiv; ring).
    rewrite Hform, <- Heq1, <- Heq2.
    field; lra.
  }
  apply (proj2 (Qle_comp _ _ Heq _ _ (Qeq_refl _))).
  assert (H1 := Qmult_le_compat_r _ _ _ Hi1sat HmQ).
  assert (H2 := Qmult_le_compat_r _ _ _ Hi2sat HnQ).
  apply (proj1 (Qle_comp _ _ (Qeq_refl _) _ _ Heq3)).
  cbn in H1,H2 |- *.
  lra.
Qed.

Lemma checked_hull_sound : forall s k mat source target cs,
  0 < s ->
  check_hull s k mat source target cs = true ->
  forall x y, hull source x y ->
  let '(x',y') := transform s k mat x y in
  hull target x' y'.
Proof.
  intros s k mat source target cs Hs Hcheck x y Hsource.
  unfold check_hull in Hcheck.
  apply andb_true_iff in Hcheck. destruct Hcheck as [Htarget Hchecks].
  apply (proj1 (list_eqb_eq _ ineq_eqb_eq _ _)) in Htarget.
  subst target. cbn [transform]. destruct mat as [m00 m01 m10 m11].
  induction cs as [|c cs IH]; cbn in Hchecks |- *.
  - constructor.
  - apply andb_true_iff in Hchecks. destruct Hchecks as [Hc Hcs].
    constructor.
    + apply (certificate_sound s k (Mat m00 m01 m10 m11) source c Hs Hc x y Hsource).
    + apply IH; exact Hcs.
Qed.

Definition zero_ok (h : list Inequality) : bool :=
  forallb (fun i => 0 <=? si_c i)%Z h.

Lemma hull_zero : forall h,
  zero_ok h = true -> hull h 0 0.
Proof.
  induction h as [|i h IH]; cbn; intros H; constructor.
  - apply andb_true_iff in H. destruct H as [Hi _].
    apply Z.leb_le in Hi. unfold satisfies. cbn.
    assert (0 <= inject_Z (si_c i))%Q by
      (change (inject_Z 0 <= inject_Z (si_c i))%Q; rewrite <- Zle_Qle; exact Hi).
    lra.
  - apply andb_true_iff in H. destruct H as [_ Hh]. apply IH; exact Hh.
Qed.

Lemma hull_convex : forall h x0 y0 x1 y1 t,
  hull h x0 y0 -> hull h x1 y1 ->
  0 <= t -> t <= 1 ->
  hull h ((1-t)*x0+t*x1) ((1-t)*y0+t*y1).
Proof.
  induction h as [|i h IH]; intros x0 y0 x1 y1 t H0 H1 Ht Ht1; constructor.
  - inversion H0 as [|? ? Hi0 Hi0rest]; subst.
    inversion H1 as [|? ? Hi1 Hi1rest]; subst.
    assert (Ht0 : 0 <= 1-t) by lra.
    assert (Hmul0 := Qmult_le_compat_r _ _ _ Hi0 Ht0).
    assert (Hmul1 := Qmult_le_compat_r _ _ _ Hi1 Ht).
    unfold satisfies in *. cbn in *.
    lra.
  - inversion H0; inversion H1; subst. eapply IH; eauto.
Qed.

Lemma hull_proper : forall h x0 y0 x1 y1,
  x0 == x1 -> y0 == y1 -> hull h x0 y0 -> hull h x1 y1.
Proof.
  intros h x0 y0 x1 y1 Hx Hy H.
  induction H as [|i h Hi Hh IH]; constructor.
  - unfold satisfies in *.
    assert (He : inject_Z (si_a i)*x0+inject_Z(si_b i)*y0 ==
                 inject_Z (si_a i)*x1+inject_Z(si_b i)*y1)
      by (rewrite Hx,Hy; reflexivity).
    apply (proj1 (Qle_comp _ _ He _ _ (Qeq_refl _))). exact Hi.
  - exact IH.
Qed.

Lemma hull_shrink : forall h x y t,
  zero_ok h = true -> hull h x y ->
  0 <= t -> t <= 1 -> hull h (t*x) (t*y).
Proof.
  intros h x y t Hzero H Ht Ht1.
  assert (Hc := hull_convex h 0 0 x y t (hull_zero h Hzero) H Ht Ht1).
  cbn in Hc.
  eapply (hull_proper h ((1-t)*0+t*x) ((1-t)*0+t*y) (t*x) (t*y));
    try ring.
  exact Hc.
Qed.

Lemma s_pos : 0 < s.
Proof. vm_compute. reflexivity. Qed.

Lemma s_lt_1 : s < 1.
Proof. vm_compute. reflexivity. Qed.

Lemma s_nonzero : ~ s == 0.
Proof. apply Qnot_eq_sym, Qlt_not_eq. exact s_pos. Qed.
