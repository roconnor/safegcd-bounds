Require Import List ZArith QArith Qpower Lqa Lra Field Psatz.
Require Import divsteps_cert divsteps_data divsteps_w divsteps_instances.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Definition C : Q := 131072#213981.

Lemma C_pos : 0 < C.
Proof. vm_compute; reflexivity. Qed.

Lemma C_nonzero : ~ C == 0.
Proof. apply Qnot_eq_sym,Qlt_not_eq; exact C_pos. Qed.

Lemma outer_sound_C : forall x y, hull H1 x y ->
  hull Houter (C*C*x) (C*C*y).
Proof.
  intros x y H.
  replace (17179869184#45787868361)%Q with (C*C) by
    (unfold C; vm_compute; reflexivity).
  exact (outer_sound x y H).
Qed.

Lemma Houter_y : forall x y, hull Houter x y ->
  (inject_Z (-213981)*y <= inject_Z 131072) /\
  (inject_Z 213981*y <= inject_Z 131072).
Proof.
  intros x y H. unfold Houter,hull in H.
  inversion H as [|? ? Hneg Hrest]; subst.
  inversion Hrest as [|? ? Hpos Hrest2]; subst.
  unfold satisfies in Hneg,Hpos. cbn in Hneg,Hpos.
  rewrite ?Qmult_0_l, ?Qplus_0_l in Hneg,Hpos.
  split; assumption.
Qed.

Lemma shrink_C : forall X Y t, 0 < t -> t <= C ->
  hull H1 (X/t) (Y/t) ->
  hull H1 (X/C) (Y/C).
Proof.
  intros X Y t Ht Htc H.
  set (l := t/C).
  assert (Hl0 : 0 <= l).
  { unfold l. apply Qle_shift_div_l; [exact C_pos|lra]. }
  assert (Hl1 : l <= 1).
  { unfold l. apply Qle_shift_div_r; [exact C_pos|lra]. }
  assert (Hsh := hull_shrink H1 _ _ l H1_zero_ok_w H Hl0 Hl1).
  eapply (hull_proper H1 (l*(X/t)) (l*(Y/t))); [| | exact Hsh];
    unfold l; field; repeat split; try apply C_nonzero;
    apply Qnot_eq_sym,Qlt_not_eq; exact Ht.
Qed.

Lemma shrink_C_s : forall X Y t, 0 < t -> t*s <= C ->
  hull H1 (X*s/t) (Y*s/t) ->
  hull H1 (X*s^2/C) (Y*s^2/C).
Proof.
  intros X Y t Ht Htc H.
  set (l := t*s/C).
  assert (Hl0 : 0 <= l).
  { unfold l. apply Qle_shift_div_l; [exact C_pos|].
    assert (0 < t*s) by (apply Qmult_lt_0_compat; [assumption|exact s_pos]). lra. }
  assert (Hl1 : l <= 1).
  { unfold l. apply Qle_shift_div_r; [exact C_pos|lra]. }
  assert (Hsh := hull_shrink H1 _ _ l H1_zero_ok_w H Hl0 Hl1).
  eapply (hull_proper H1 (l*(X*s/t)) (l*(Y*s/t))); [| | exact Hsh];
    unfold l; rewrite s_two; field_simplify_eq; try ring; repeat split; try apply C_nonzero;
    try apply s_nonzero; apply Qnot_eq_sym,Qlt_not_eq; exact Ht.
Qed.

Lemma outer_cancel : forall z, C*C*(z/C) == C*z.
Proof. intros z. field. apply C_nonzero. Qed.

Lemma Q_facet_s2 : forall a b c x y,
  a*((x-2*y)*s^2/C)+b*(x*s^2/C) <= c ->
  ((a+b)*(s^2/C))*x+((-2*a)*(s^2/C))*y <= c.
Proof.
  intros a b c x y H.
  assert (E : a*((x-2*y)*s^2/C)+b*(x*s^2/C) ==
    ((a+b)*(s^2/C))*x+((-2*a)*(s^2/C))*y) by (unfold Qdiv; ring).
  rewrite E in H. exact H.
Qed.

Lemma s2_C : s^2/C == (9007208771786109#9007199254740992).
Proof. unfold C,s. vm_compute. reflexivity. Qed.

Lemma s_three_value : s^3 == (8636196681392463#18014398509481984).
Proof. unfold s. vm_compute. reflexivity. Qed.

Lemma s4_C : (s*s)*(s*s)/C ==
  (379144923420960861951023901#618970019642690137449562112).
Proof. unfold C,s. vm_compute. reflexivity. Qed.

Lemma Q_facet_s4_1 : forall a b c x y,
  a*((x-4*y)*(s*s)*(s*s)/C)+b*(2*x*(s*s)*(s*s)/C) <= c ->
  ((a+2*b)*((s*s)*(s*s)/C))*x+((-4*a)*((s*s)*(s*s)/C))*y <= c.
Proof.
  intros a b c x y H.
  assert (E : a*((x-4*y)*(s*s)*(s*s)/C)+b*(2*x*(s*s)*(s*s)/C) ==
    ((a+2*b)*((s*s)*(s*s)/C))*x+((-4*a)*((s*s)*(s*s)/C))*y) by (unfold Qdiv; ring).
  rewrite E in H. exact H.
Qed.

Lemma Q_facet_s4_3 : forall a b c x y,
  a*((3*x-4*y)*(s*s)*(s*s)/C)+b*(2*x*(s*s)*(s*s)/C) <= c ->
  ((3*a+2*b)*((s*s)*(s*s)/C))*x+((-4*a)*((s*s)*(s*s)/C))*y <= c.
Proof.
  intros a b c x y H.
  assert (E : a*((3*x-4*y)*(s*s)*(s*s)/C)+b*(2*x*(s*s)*(s*s)/C) ==
    ((3*a+2*b)*((s*s)*(s*s)/C))*x+((-4*a)*((s*s)*(s*s)/C))*y) by (unfold Qdiv; ring).
  rewrite E in H. exact H.
Qed.

Lemma hull_nth_error : forall h n i x y,
  nth_error h n = Some i -> hull h x y -> satisfies i x y.
Proof.
  intros h n i x y Hn H. unfold hull in H. rewrite Forall_forall in H.
  apply H, nth_error_In with (l:=h)(n:=n); exact Hn.
Qed.

Lemma outer_y_mul : forall X Y t, 0 < t ->
  hull H1 (X/t) (Y/t) ->
  (-213981*(C*C*Y) <= 131072*t) /\
  (213981*(C*C*Y) <= 131072*t).
Proof.
  intros X Y t Ht H.
  assert (Ho0 := outer_sound_C _ _ H).
  assert (Ho : hull Houter (C*C*X/t) (C*C*Y/t)).
  { eapply hull_proper; [| | exact Ho0]; unfold Qdiv; ring. }
  apply Houter_y in Ho. destruct Ho as [Ho1 Ho2].
  assert (Ht0 : 0 <= t) by lra.
  assert (Ho1m := Qmult_le_compat_r _ _ _ Ho1 Ht0).
  assert (Ho2m := Qmult_le_compat_r _ _ _ Ho2 Ht0).
  assert (Hcancel : forall a b, a*((C*C*b)/t)*t == a*(C*C*b)).
  { intros a b. field. apply Qnot_eq_sym,Qlt_not_eq; exact Ht. }
  rewrite Hcancel in Ho1m,Ho2m. split; assumption.
Qed.

Lemma lattice_zero : forall x y t, 0 < t -> y <> 0%Z ->
  W 0 (inject_Z x/t) (inject_Z y/t) -> C <= t*s^0.
Proof.
  intros x y t Ht Hy HW.
  cbn -[Qpower] in HW.
  assert (H0 : hull H1 (inject_Z x/t) (inject_Z y/t)).
  { eapply (hull_proper H1
      (inject_Z x/t*s^0) (inject_Z y/t*(2*s)^0)); [| | exact HW];
      rewrite Qpower_0_r; ring. }
  assert (Ho := outer_y_mul _ _ _ Ht H0). destruct Ho as [Ho1 Ho2].
  rewrite Qpower_0_r,Qmult_1_r.
  destruct (Z.lt_trichotomy y 0) as [Hyneg|[Hy0|Hypos]]; [|contradiction|].
  - assert (HynegQ : inject_Z y <= -1).
    { change (inject_Z y <= inject_Z (-1)). rewrite <- Zle_Qle. lia. }
    unfold C in Ho1 |- *. unfold inject_Z in Ho1,HynegQ. cbn in Ho1,HynegQ. lra.
  - assert (HyposQ : 1 <= inject_Z y).
    { change (inject_Z 1 <= inject_Z y). rewrite <- Zle_Qle. lia. }
    unfold C in Ho2 |- *. unfold inject_Z in Ho2,HyposQ. cbn in Ho2,HyposQ. lra.
Qed.

Lemma lattice_one : forall x y t, 0 < t -> y <> 0%Z ->
  W 1 (inject_Z x/t) (inject_Z y/t) -> C <= t*s^1.
Proof.
  intros x y t Ht Hy HW.
  cbn -[Qpower] in HW.
  assert (H0 : hull H1 (inject_Z x*s/t) (inject_Z (2*y)*s/t)).
  { eapply (hull_proper H1
      (inject_Z x/t*s^1) (inject_Z y/t*(2*s)^1)).
  - rewrite Qpower_1_r. unfold Qdiv; ring.
  - rewrite Qpower_1_r, inject_Z_mult. unfold Qdiv; ring.
  - exact HW. }
  assert (Ho := outer_y_mul _ _ _ Ht H0). destruct Ho as [Ho1 Ho2].
  rewrite Qpower_1_r. rewrite inject_Z_mult in Ho1,Ho2.
  destruct (Z.lt_trichotomy y 0) as [Hyneg|[Hy0|Hypos]]; [|contradiction|].
  - assert (HynegQ : inject_Z y <= -1).
    { change (inject_Z y <= inject_Z (-1)). rewrite <- Zle_Qle. lia. }
    unfold C,s in Ho1 |- *. unfold inject_Z in Ho1,HynegQ. cbn in Ho1,HynegQ. lra.
  - assert (HyposQ : 1 <= inject_Z y).
    { change (inject_Z 1 <= inject_Z y). rewrite <- Zle_Qle. lia. }
    unfold C,s in Ho2 |- *. unfold inject_Z in Ho2,HyposQ. cbn in Ho2,HyposQ. lra.
Qed.

Lemma lattice_big_aux : forall c i x y t,
  (32#33) <= c -> (2 <= i)%Z -> 0 < t -> y <> 0%Z ->
  hull H1 (c*(inject_Z x/t)*s^i)
    (c*(inject_Z y/t)*(2*s)^i) ->
  C < t*s^i.
Proof.
  intros c i x y t Hc Hi Ht Hy H.
  destruct (Qlt_le_dec C (t*s^i)) as [Hgt|Hle]; [exact Hgt|].
  exfalso.
  set (q := 2*s^2).
  set (l := t*s^i/C).
  assert (Hsp : 0 < s^i) by (apply Qpower_0_lt; exact s_pos).
  assert (Hl0 : 0 <= l).
  { unfold l. apply Qle_shift_div_l; [exact C_pos|].
    assert (0 < t*s^i) by (apply Qmult_lt_0_compat; assumption). lra. }
  assert (Hl1 : l <= 1).
  { unfold l. apply Qle_shift_div_r; [exact C_pos|lra]. }
  assert (Hsh := hull_shrink H1 _ _ l H1_zero_ok_w H Hl0 Hl1).
  assert (Hpow : (2*s)^i*s^i == q^i).
  { assert (E : (2*s)*s == 2*s^2).
    { rewrite s_two. ring. }
    unfold q. rewrite <- (Qmult_power (2*s) s i), E. reflexivity. }
  assert (HY : l*(c*(inject_Z y/t)*(2*s)^i) == c*inject_Z y*q^i/C).
  { unfold l. rewrite <- Hpow. set (T := s^i).
    field; repeat split; try apply C_nonzero;
    apply Qnot_eq_sym,Qlt_not_eq; exact Ht. }
  assert (Hnorm := hull_proper H1
    (l*(c*(inject_Z x/t)*s^i))
    (l*(c*(inject_Z y/t)*(2*s)^i))
    (l*(c*(inject_Z x/t)*s^i))
    (c*inject_Z y*q^i/C)
    (Qeq_refl _) HY Hsh).
  assert (Ho := outer_sound_C _ _ Hnorm). apply Houter_y in Ho.
  destruct Ho as [Ho1 Ho2]. rewrite outer_cancel in Ho1,Ho2.
  assert (Hq1 : 1 <= q) by (unfold q,s,Qle; cbn; lia).
  assert (Hpowle : q^2 <= q^i) by (apply Qpower_le_compat_l; assumption).
  assert (Hq2 : 0 <= q^2) by (apply Qpower_0_le; lra).
  assert (Hconst : 131072 < 213981*C*c*q^2).
  { assert (Hconst0 : 131072 < 213981*C*(32#33)*q^2).
    { unfold q,C,s. vm_compute. reflexivity. }
    assert (Hk0 : 0 <= 213981*C*q^2).
    { assert (HC0 : 0 <= C) by (apply Qlt_le_weak; exact C_pos).
      apply Qmult_le_0_compat; [|exact Hq2].
      apply Qmult_le_0_compat; [lra|exact HC0]. }
    assert (Hmul := Qmult_le_compat_r _ _ _ Hc Hk0).
    assert (E : c*(213981*C*q^2) == 213981*C*c*q^2) by ring.
    rewrite E in Hmul. eapply Qlt_le_trans; eauto. }
  assert (Hc0 : 0 <= 213981*C*c).
  { assert (HC0 : 0 <= C) by (apply Qlt_le_weak; exact C_pos).
    assert (Hc00 : 0 <= c) by lra.
    apply Qmult_le_0_compat; [|exact Hc00].
    apply Qmult_le_0_compat; [lra|exact HC0]. }
  assert (H01 : 0 <= (1:Q)) by lra.
  destruct (Z.lt_trichotomy y 0) as [Hyneg|[Hy0|Hypos]]; [ |contradiction|].
  - assert (Hy1 : 1 <= inject_Z (-y)).
    { change (inject_Z 1 <= inject_Z (-y)). rewrite <- Zle_Qle. lia. }
    assert (Hmul := Qmult_le_compat_nonneg 1 (inject_Z (-y)) (q^2) (q^i)
      (conj H01 Hy1) (conj Hq2 Hpowle)).
    assert (Hmulc := Qmult_le_compat_r _ _ _ Hmul Hc0).
    rewrite inject_Z_opp in Hmulc.
    assert (E1 : (1*q^2)*(213981*C*c) == 213981*C*c*q^2) by ring.
    assert (E2 : ((-inject_Z y)*q^i)*(213981*C*c) ==
      -213981*(C*(c*inject_Z y*q^i))) by ring.
    rewrite E1,E2 in Hmulc.
    change (-213981*(C*(c*inject_Z y*q^i)) <= 131072) in Ho1.
    apply (Qlt_irrefl 131072).
    eapply Qlt_le_trans; [exact Hconst|].
    eapply Qle_trans; [exact Hmulc|exact Ho1].
  - assert (Hy1 : 1 <= inject_Z y).
    { change (inject_Z 1 <= inject_Z y). rewrite <- Zle_Qle. lia. }
    assert (Hmul := Qmult_le_compat_nonneg 1 (inject_Z y) (q^2) (q^i)
      (conj H01 Hy1) (conj Hq2 Hpowle)).
    assert (Hmulc := Qmult_le_compat_r _ _ _ Hmul Hc0).
    assert (E1 : (1*q^2)*(213981*C*c) == 213981*C*c*q^2) by ring.
    assert (E2 : (inject_Z y*q^i)*(213981*C*c) ==
      213981*(C*(c*inject_Z y*q^i))) by ring.
    rewrite E1,E2 in Hmulc.
    change (213981*(C*(c*inject_Z y*q^i)) <= 131072) in Ho2.
    apply (Qlt_irrefl 131072).
    eapply Qlt_le_trans; [exact Hconst|].
    eapply Qle_trans; [exact Hmulc|exact Ho2].
Qed.

Lemma lattice_big : forall i x y t, (2 <= i)%Z -> 0 < t -> y <> 0%Z ->
  W i (inject_Z x/t) (inject_Z y/t) -> C < t*s^i.
Proof.
  intros i x y t Hi Ht Hy HW.
  unfold W in HW.
  assert (E1 : (i =? -1)%Z = false) by (apply Z.eqb_neq; lia).
  assert (EL : (i <? -1)%Z = false) by (apply Z.ltb_ge; lia).
  rewrite E1,EL in HW.
  apply (lattice_big_aux 1 i x y t); try lra; try lia; try assumption.
  eapply hull_proper; [| | exact HW]; ring.
Qed.

Lemma lattice_pos : forall i x y t, (0 <= i)%Z -> 0 < t -> y <> 0%Z ->
  W i (inject_Z x/t) (inject_Z y/t) -> C <= t*s^i.
Proof.
  intros i x y t Hi Ht Hy HW.
  destruct (Z.eq_dec i 0) as [->|H0].
  { apply (lattice_zero x y t); assumption. }
  destruct (Z.eq_dec i 1) as [->|H1].
  { apply (lattice_one x y t); assumption. }
  apply Qlt_le_weak. apply (lattice_big i x y t); try lia; assumption.
Qed.

Lemma lattice_neg1 : forall x y t, 0 < t -> x <> 0%Z -> y <> 0%Z ->
  W (-1) (inject_Z x/t) (inject_Z y/t) -> C <= t*s.
Proof.
  intros x y t Ht Hx Hy HW.
  cbn -[Qpower] in HW.
  destruct HW as [HW|[HW|HW]].
  - destruct (Qlt_le_dec (t*s) C) as [Hlt|Hge]; [|exact Hge].
    exfalso.
    assert (H0 : hull H1 ((inject_Z x-2*inject_Z y)*s/t) (inject_Z x*s/t)).
    { eapply hull_proper; [| | exact HW]; unfold Qdiv; ring. }
    assert (Hs := shrink_C_s (inject_Z x-2*inject_Z y) (inject_Z x)
      t Ht (Qlt_le_weak _ _ Hlt) H0).
    assert (Ho := outer_sound_C _ _ Hs). apply Houter_y in Ho.
    destruct Ho as [Ho1 Ho2]. rewrite outer_cancel in Ho1,Ho2.
    unfold C,s in Ho1,Ho2.
    assert (Hxl : (-2 < x)%Z).
    { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < 2)%Z).
    { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
    assert (Hx' : (x = -1 \/ x = 0 \/ x = 1)%Z) by lia.
    destruct Hx' as [Hxneg|[Hx0|Hxpos]]; [|contradiction|].
    + subst x.
      assert (Hf0 := hull_nth_error H1 0
        (Ineq (-3416915968) (-2109603840) 11918053411) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      assert (Hf9 := hull_nth_error H1 13
        (Ineq 16687 (-52268) 68955) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      unfold satisfies in Hf0,Hf9. cbn in Hf0,Hf9.
      assert (Hf0n := Q_facet_s2 _ _ _ _ _ Hf0).
      assert (Hf9n := Q_facet_s2 _ _ _ _ _ Hf9).
      clear Hf0 Hf9. rewrite s2_C in Hf0n,Hf9n. cbn in Hf0n,Hf9n.
      assert (Hyl : (-1 < y)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      assert (Hyu : (y < 1)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      lia.
    + subst x.
      assert (Hf21 := hull_nth_error H1 22
        (Ineq 3011051520 (-385482752) 8025075315) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      assert (Hf33 := hull_nth_error H1 37
        (Ineq (-16687) 52268 68955) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      unfold satisfies in Hf21,Hf33. cbn in Hf21,Hf33.
      assert (Hf21n := Q_facet_s2 _ _ _ _ _ Hf21).
      assert (Hf33n := Q_facet_s2 _ _ _ _ _ Hf33).
      clear Hf21 Hf33. rewrite s2_C in Hf21n,Hf33n. cbn in Hf21n,Hf33n.
      assert (Hyl : (-1 < y)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      assert (Hyu : (y < 1)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      lia.
  - destruct (Qlt_le_dec (t*s) C) as [Hlt|Hge]; [|exact Hge].
    exfalso.
    assert (H0 : hull H1 (((inject_Z x-4*inject_Z y)*s^2)*s/t)
      ((2*inject_Z x*s^2)*s/t)).
    { eapply hull_proper; [| | exact HW]; unfold Qdiv; ring. }
    assert (Hs := shrink_C_s ((inject_Z x-4*inject_Z y)*s^2)
      (2*inject_Z x*s^2) t Ht (Qlt_le_weak _ _ Hlt) H0).
    assert (Ho := outer_sound_C _ _ Hs). apply Houter_y in Ho.
    destruct Ho as [Ho1 Ho2]. rewrite outer_cancel in Ho1,Ho2.
    unfold C,s in Ho1,Ho2.
    assert (Hxl : (-2 < x)%Z).
    { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < 2)%Z).
    { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
    assert (Hx' : (x = -1 \/ x = 0 \/ x = 1)%Z) by lia.
    destruct Hx' as [Hxneg|[Hx0|Hxpos]]; [|contradiction|].
    + subst x.
      assert (Hf0 := hull_nth_error H1 0
        (Ineq (-3416915968) (-2109603840) 11918053411) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      assert (Hf9 := hull_nth_error H1 9
        (Ineq 484966400 (-3682205696) 5291007331) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      unfold satisfies in Hf0,Hf9. cbn in Hf0,Hf9.
      assert (Hf0n := Q_facet_s4_1 _ _ _ _ _ Hf0).
      assert (Hf9n := Q_facet_s4_1 _ _ _ _ _ Hf9).
      clear Hf0 Hf9. rewrite s4_C in Hf0n,Hf9n. cbn in Hf0n,Hf9n.
      assert (Hyl : (-1 < y)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      assert (Hyu : (y < 1)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      lia.
    + subst x.
      assert (Hf22 := hull_nth_error H1 22
        (Ineq 3011051520 (-385482752) 8025075315) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      assert (Hf33 := hull_nth_error H1 33
        (Ineq (-484966400) 3682205696 5291007331) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      unfold satisfies in Hf22,Hf33. cbn in Hf22,Hf33.
      assert (Hf22n := Q_facet_s4_1 _ _ _ _ _ Hf22).
      assert (Hf33n := Q_facet_s4_1 _ _ _ _ _ Hf33).
      clear Hf22 Hf33. rewrite s4_C in Hf22n,Hf33n. cbn in Hf22n,Hf33n.
      assert (Hyl : (-1 < y)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      assert (Hyu : (y < 1)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      lia.
  - destruct (Qlt_le_dec (t*s) C) as [Hlt|Hge]; [|exact Hge].
    exfalso.
    assert (H0 : hull H1 (((3*inject_Z x-4*inject_Z y)*s^2)*s/t)
      ((2*inject_Z x*s^2)*s/t)).
    { eapply hull_proper; [| | exact HW]; unfold Qdiv; ring. }
    assert (Hs := shrink_C_s ((3*inject_Z x-4*inject_Z y)*s^2)
      (2*inject_Z x*s^2) t Ht (Qlt_le_weak _ _ Hlt) H0).
    assert (Ho := outer_sound_C _ _ Hs). apply Houter_y in Ho.
    destruct Ho as [Ho1 Ho2]. rewrite outer_cancel in Ho1,Ho2.
    unfold C,s in Ho1,Ho2.
    assert (Hxl : (-2 < x)%Z).
    { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
    assert (Hxu : (x < 2)%Z).
    { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
    assert (Hx' : (x = -1 \/ x = 0 \/ x = 1)%Z) by lia.
    destruct Hx' as [Hxneg|[Hx0|Hxpos]]; [|contradiction|].
    + subst x.
      assert (Hf0 := hull_nth_error H1 0
        (Ineq (-3416915968) (-2109603840) 11918053411) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      assert (Hf12 := hull_nth_error H1 12
        (Ineq 3309568 (-12746752) 17268495) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      unfold satisfies in Hf0,Hf12. cbn in Hf0,Hf12.
      assert (Hf0n := Q_facet_s4_3 _ _ _ _ _ Hf0).
      assert (Hf12n := Q_facet_s4_3 _ _ _ _ _ Hf12).
      clear Hf0 Hf12. rewrite s4_C in Hf0n,Hf12n. cbn in Hf0n,Hf12n.
      assert (Hyl : (-1 < y)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      assert (Hyu : (y < 1)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      lia.
    + subst x.
      assert (Hf21 := hull_nth_error H1 21
        (Ineq 10747904 (-7471104) 30781929) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      assert (Hf36 := hull_nth_error H1 36
        (Ineq (-3309568) 12746752 17268495) _ _
        (ltac:(vm_compute; reflexivity)) Hs).
      unfold satisfies in Hf21,Hf36. cbn in Hf21,Hf36.
      assert (Hf21n := Q_facet_s4_3 _ _ _ _ _ Hf21).
      assert (Hf36n := Q_facet_s4_3 _ _ _ _ _ Hf36).
      clear Hf21 Hf36. rewrite s4_C in Hf21n,Hf36n. cbn in Hf21n,Hf36n.
      assert (Hyl : (-1 < y)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      assert (Hyu : (y < 1)%Z).
      { rewrite Zlt_Qlt. unfold inject_Z in *; cbn; lra. }
      lia.
Qed.
