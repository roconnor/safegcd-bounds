Require Import List ZArith QArith Qpower Lqa Lra Field Psatz.
Require Import divsteps_def divsteps_cert divsteps_lattice divsteps_instances divsteps_data divsteps_w divsteps_w_cases.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Definition i (st : divsteps.State) : Z := divsteps.delta st - 1.

Definition delta_offset (i : Z) : Z :=
  if (i <? 0)%Z then Z.max 0 (-i-2) else i.

Lemma i_of_delta : forall st (k:Z),
  divsteps.delta st = k -> i st = (k-1)%Z.
Proof. intros st k H. unfold i. rewrite H. reflexivity. Qed.

Lemma f_odd_iter : forall n st,
  Z.Odd (divsteps.f st) -> Z.Odd (divsteps.f (Nat.iter n divsteps.step st)).
Proof.
  induction n as [|n IH]; intros st Hf; [exact Hf|].
  cbn [Nat.iter]. apply divsteps.odd_step. apply IH. exact Hf.
Qed.

Lemma i_step_even : forall st,
  Z.even (divsteps.g st) = true ->
  i (divsteps.step st) = (1 + i st)%Z.
Proof.
  intros st Hg. unfold i,divsteps.step.
  cbn -[Z.ltb Z.add Z.sub]. rewrite Hg. cbn [divsteps.delta]. unfold INC. ring.
Qed.

Lemma i_step_odd_pos : forall st,
  Z.even (divsteps.g st) = false ->
  (0 <? divsteps.delta st) = true ->
  i (divsteps.step st) = (-i st-1)%Z.
Proof.
  intros st Hg Hd. unfold i,divsteps.step.
  cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hd. cbn [divsteps.delta]. unfold INC. ring.
Qed.

Lemma i_step_odd_neg : forall st,
  Z.even (divsteps.g st) = false ->
  (0 <? divsteps.delta st) = false ->
  i (divsteps.step st) = (1 + i st)%Z.
Proof.
  intros st Hg Hd. unfold i,divsteps.step.
  cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hd. cbn [divsteps.delta]. unfold INC. ring.
Qed.

Lemma delta_positive_iff : forall st,
  ((0 < divsteps.delta st)%Z <-> (0 <= i st)%Z).
Proof. intros st. unfold i. lia. Qed.

Lemma init_i : forall f g, i (divsteps.init f g) = 0%Z.
Proof. intros. reflexivity. Qed.

Lemma inject_half : forall z, Z.Even z ->
  inject_Z (z/2) == inject_Z z/(2:Q).
Proof.
  intros z [k ->]. replace (2*k)%Z with (k*2)%Z by ring.
  rewrite Z.div_mul by lia. rewrite inject_Z_mult.
  change (inject_Z 2) with (2:Q). field.
Qed.

Lemma Q_unit_step : forall z u n, (0 < u)%Q ->
  inject_Z z/(u*s^(Z.of_nat (S n))) ==
  (inject_Z z/(u*s^(Z.of_nat n)))/s.
Proof.
  intros z u n Hu. rewrite Qpower_nat_succ.
  assert (Hunz : ~ u == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hu).
  assert (Hsp : 0 < s^(Z.of_nat n)) by (apply Qpower_0_lt; exact s_pos).
  assert (Hsnz : ~ s^(Z.of_nat n) == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hsp).
  field. repeat split; try assumption; apply s_nonzero.
Qed.

Lemma Q_half_step : forall z u n, (0 < u)%Q -> Z.Even z ->
  inject_Z (z/2)/(u*s^(Z.of_nat (S n))) ==
  (inject_Z z/(u*s^(Z.of_nat n)))/(2*s).
Proof.
  intros z u n Hu Hz. rewrite inject_half by exact Hz.
  rewrite Qpower_nat_succ.
  assert (Hunz : ~ u == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hu).
  assert (Hsp : 0 < s^(Z.of_nat n)) by (apply Qpower_0_lt; exact s_pos).
  assert (Hsnz : ~ s^(Z.of_nat n) == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hsp).
  field. repeat split; try assumption; try apply s_nonzero.
Qed.

Lemma Q_add_div : forall a b d, (a+b)/d == a/d+b/d.
Proof. intros. unfold Qdiv. ring. Qed.

Lemma Q_sub_div : forall a b d, (a-b)/d == a/d-b/d.
Proof. intros. unfold Qminus,Qdiv. ring. Qed.

Lemma Q_opp_div : forall a d, (-a)/d == -(a/d).
Proof. intros. unfold Qdiv. ring. Qed.

Lemma W_proper : forall i x x' y y',
  x == x' -> y == y' -> W i x y -> W i x' y'.
Proof.
  intros i x x' y y' Ex Ey HW. unfold W in *.
  destruct (i =? -1)%Z.
  - destruct HW as [HW|[HW|HW]].
    + left. eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
    + right; left. eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
    + right; right. eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
  - destruct (i <? -1)%Z.
    + eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
    + eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
Qed.

Lemma checked_transition0 : forall i x y, W i x y ->
  W (1+i) (x/s) (y/(2*s)).
Proof.
  exact (W_transition0 h1_neg1_even_sound h1_neg2_ee_sound h1_neg2_eo_sound
    h1_eighth_plus_sound h1_shear_plus_sound h1_shear_minus_sound).
Qed.

Lemma checked_transition1 : forall i x y, W i x y ->
  if (i <? 0)%Z then W (1+i) (x/s) ((y+x)/(2*s))
  else W (-i-1) (y/s) ((y-x)/(2*s)).
Proof.
  exact (W_transition1 h1_neg1_odd_sound h1_neg2_oe_sound
    h1_neg2_oo_sound h1_eighth_minus_sound h1_shear_plus_sound h1_shear_minus_sound).
Qed.

Lemma odd_add_even : forall f g, Z.Odd f -> Z.even g = false -> Z.Even (g+f).
Proof.
  intros f g Hf Hg. apply Z.odd_spec in Hf.
  assert (Hgo : Z.odd g = true) by (rewrite <- Z.negb_even,Hg; reflexivity).
  rewrite <- Z.even_spec,Z.even_add,!Zeven.Zeven_odd_bool,Hgo,Hf. reflexivity.
Qed.

Lemma odd_sub_even : forall f g, Z.Odd f -> Z.even g = false -> Z.Even (g-f).
Proof.
  intros f g Hf Hg. apply Z.odd_spec in Hf.
  assert (Hgo : Z.odd g = true) by (rewrite <- Z.negb_even,Hg; reflexivity).
  rewrite <- Z.even_spec,Z.even_sub,!Zeven.Zeven_odd_bool,Hgo,Hf. reflexivity.
Qed.

Lemma stability_step : forall n st u, (0 < u)%Q ->
  Z.Odd (divsteps.f st) ->
  W (i st)
    (inject_Z (divsteps.f st)/(u*s^(Z.of_nat n)))
    (inject_Z (divsteps.g st)/(u*s^(Z.of_nat n))) ->
  W (i (divsteps.step st))
    (inject_Z (divsteps.f (divsteps.step st))/(u*s^(Z.of_nat (S n))))
    (inject_Z (divsteps.g (divsteps.step st))/(u*s^(Z.of_nat (S n)))).
Proof.
  intros n st u Hu Hf HW. destruct (Z.even (divsteps.g st)) eqn:Hg.
  - assert (Ei := i_step_even st Hg).
    assert (Ef : divsteps.f (divsteps.step st) = divsteps.f st).
    { unfold divsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg. reflexivity. }
    assert (Eg : divsteps.g (divsteps.step st) = (divsteps.g st/2)%Z).
    { unfold divsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg. reflexivity. }
    rewrite Ei,Ef,Eg.
    pose proof (checked_transition0 _ _ _ HW) as HWt.
    eapply W_proper; [| |exact HWt].
    + symmetry. apply Q_unit_step. exact Hu.
    + symmetry. apply Q_half_step; [exact Hu|]. rewrite <- Z.even_spec. exact Hg.
  - destruct (0 <? divsteps.delta st) eqn:Hdpos.
    + assert (Ei := i_step_odd_pos st Hg Hdpos).
      assert (Ef : divsteps.f (divsteps.step st) = divsteps.g st).
      { unfold divsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      assert (Eg : divsteps.g (divsteps.step st) = ((divsteps.g st-divsteps.f st)/2)%Z).
      { unfold divsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      rewrite Ei,Ef,Eg.
      pose proof (checked_transition1 _ _ _ HW) as HWt.
      assert (Hi : (0 <= i st)%Z).
      { apply Z.ltb_lt in Hdpos. apply (proj1 (delta_positive_iff st)). exact Hdpos. }
      assert (Esign : (i st <? 0)%Z = false) by (apply Z.ltb_ge; exact Hi).
      rewrite Esign in HWt. eapply W_proper; [| |exact HWt].
      * symmetry. apply Q_unit_step. exact Hu.
      * assert (Ehalf := Q_half_step (divsteps.g st-divsteps.f st) u n Hu
          (odd_sub_even _ _ Hf Hg)).
        unfold Z.sub in Ehalf. rewrite inject_Z_plus,inject_Z_opp,Q_add_div,Q_opp_div in Ehalf. symmetry. unfold Qminus,Z.sub. exact Ehalf.
    + assert (Ei := i_step_odd_neg st Hg Hdpos).
      assert (Ef : divsteps.f (divsteps.step st) = divsteps.f st).
      { unfold divsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      assert (Eg : divsteps.g (divsteps.step st) = ((divsteps.g st+divsteps.f st)/2)%Z).
      { unfold divsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      rewrite Ei,Ef,Eg.
      pose proof (checked_transition1 _ _ _ HW) as HWt.
      assert (Hi : (i st < 0)%Z).
      { apply Z.ltb_ge in Hdpos.
        destruct (Z.lt_trichotomy (i st) 0) as [Hlt|[Heq|Hgt]]; [exact Hlt| |];
          assert (Hle : (0 <= i st)%Z) by lia;
          apply (proj2 (delta_positive_iff st)) in Hle; lia. }
      assert (Esign : (i st <? 0)%Z = true) by (apply Z.ltb_lt; exact Hi).
      rewrite Esign in HWt. eapply W_proper; [| |exact HWt].
      * symmetry. apply Q_unit_step. exact Hu.
      * assert (Ehalf := Q_half_step (divsteps.g st+divsteps.f st) u n Hu
          (odd_add_even _ _ Hf Hg)).
        rewrite inject_Z_plus,Q_add_div in Ehalf. symmetry. exact Ehalf.
Qed.

Lemma stability_iter : forall n st u, (0 < u)%Q ->
  Z.Odd (divsteps.f st) ->
  W (i st) (inject_Z (divsteps.f st)/u) (inject_Z (divsteps.g st)/u) ->
  W (i (Nat.iter n divsteps.step st))
    (inject_Z (divsteps.f (Nat.iter n divsteps.step st))/(u*s^(Z.of_nat n)))
    (inject_Z (divsteps.g (Nat.iter n divsteps.step st))/(u*s^(Z.of_nat n))).
Proof.
  induction n as [|n IH]; intros st u Hu Hf HW.
  - simpl. eapply W_proper; [| |exact HW]; rewrite Qmult_1_r; reflexivity.
  - simpl. apply stability_step; try assumption.
    + apply f_odd_iter. exact Hf.
    + apply IH; assumption.
Qed.

Lemma iteration_stability : forall n f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  W (i (Nat.iter n divsteps.step (divsteps.init f g)))
    (inject_Z (divsteps.f (Nat.iter n divsteps.step (divsteps.init f g)))/
      (u*s^(Z.of_nat n)))
    (inject_Z (divsteps.g (Nat.iter n divsteps.step (divsteps.init f g)))/
      (u*s^(Z.of_nat n))).
Proof.
  intros n f g u Hu Hf H. apply stability_iter.
  - exact Hu.
  - cbn [divsteps.f]. exact Hf.
  - rewrite init_i. cbn -[Qpower].
    eapply hull_proper; [| |exact H]; rewrite Qpower_0_r; ring.
Qed.

Lemma inject_Z_pos : forall z, (0 < z)%Z -> 0 < inject_Z z.
Proof.
  intros z Hz. change (inject_Z 0 < inject_Z z). rewrite <- Zlt_Qlt. exact Hz.
Qed.

Lemma scale_pos : forall u n, (0 < u)%Q ->
  0 < u*s^(Z.of_nat n).
Proof.
  intros u n Hu. apply Qmult_lt_0_compat.
  - exact Hu.
  - apply Qpower_0_lt. exact s_pos.
Qed.

Lemma delta_offset_step_negative : forall m i j,
  (j = (1+i)%Z \/ j = (-i-1)%Z) -> (j < -1)%Z ->
  (Z.of_nat (S m) + delta_offset j = Z.of_nat m + delta_offset i)%Z.
Proof.
  intros m i j [Hj|Hj] Hneg; subst j; unfold delta_offset.
  - assert (Ej : (1+i <? 0)%Z = true) by (apply Z.ltb_lt; lia).
    assert (Ei : (i <? 0)%Z = true) by (apply Z.ltb_lt; lia).
    rewrite Ej,Ei.
    destruct (0 <? -(1+i)-2)%Z eqn:Hmax.
    + apply Z.ltb_lt in Hmax. rewrite Z.max_r by lia.
      rewrite Z.max_r by lia. rewrite Nat2Z.inj_succ. lia.
    + apply Z.ltb_ge in Hmax. rewrite Z.max_l by lia. rewrite Nat2Z.inj_succ. lia.
  - assert (Ej : (-i-1 <? 0)%Z = true) by (apply Z.ltb_lt; lia).
    assert (Ei : (i <? 0)%Z = false) by (apply Z.ltb_ge; lia).
    rewrite Ej,Ei.
    destruct (0 <? -(-i-1)-2)%Z eqn:Hmax.
    + apply Z.ltb_lt in Hmax. rewrite Z.max_r by lia. rewrite Nat2Z.inj_succ. lia.
    + apply Z.ltb_ge in Hmax. rewrite Z.max_l by lia. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma i_iter_cases : forall n st,
  i (Nat.iter (S n) divsteps.step st) = (1+i (Nat.iter n divsteps.step st))%Z \/
  i (Nat.iter (S n) divsteps.step st) = (-i (Nat.iter n divsteps.step st)-1)%Z.
Proof.
  intros n st. change (Nat.iter (S n) divsteps.step st) with
    (divsteps.step (Nat.iter n divsteps.step st)).
  destruct (Z.even (divsteps.g (Nat.iter n divsteps.step st))) eqn:Hg.
  - left. apply i_step_even; assumption.
  - destruct (0 <? divsteps.delta (Nat.iter n divsteps.step st)) eqn:Hdpos.
    + right. apply i_step_odd_pos; assumption.
    + left. apply i_step_odd_neg; assumption.
Qed.

Lemma iteration_size_bound_nonneg : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%nat ->
    divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) <> 0%Z) ->
  (0 <= i (Nat.iter m divsteps.step (divsteps.init f g)))%Z ->
  C <= u*s^(Z.of_nat m +
    delta_offset (i (Nat.iter m divsteps.step (divsteps.init f g)))).
Proof.
  intros m f g u Hu Hf H Hnz Hi.
  pose proof (iteration_stability m f g u Hu Hf H) as HW.
  assert (Hg : divsteps.g (Nat.iter m divsteps.step (divsteps.init f g)) <> 0%Z).
  { apply Hnz. lia. }
  pose proof (lattice_pos _ _ _ _ Hi (scale_pos u m Hu) Hg HW) as HL.
  unfold delta_offset. rewrite (proj2 (Z.ltb_ge _ _) Hi).
  assert (Ep : s^(Z.of_nat m + i (Nat.iter m divsteps.step (divsteps.init f g))) ==
    s^(Z.of_nat m)*s^(i (Nat.iter m divsteps.step (divsteps.init f g)))).
  { apply Qpower_plus. apply s_nonzero. }
  rewrite Ep.
  assert (E : u*(s^(Z.of_nat m)*
    s^(i (Nat.iter m divsteps.step (divsteps.init f g)))) ==
    (u*s^(Z.of_nat m))*
    s^(i (Nat.iter m divsteps.step (divsteps.init f g)))) by ring.
  rewrite E. exact HL.
Qed.

Lemma iteration_size_bound_neg1 : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%nat ->
    divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) <> 0%Z) ->
  i (Nat.iter m divsteps.step (divsteps.init f g)) = (-1)%Z ->
  C <= u*s^(Z.of_nat m +
    delta_offset (i (Nat.iter m divsteps.step (divsteps.init f g)))).
Proof.
  intros m f g u Hu Hf H Hnz Hi.
  pose proof (iteration_stability m f g u Hu Hf H) as HW.
  assert (Hg : divsteps.g (Nat.iter m divsteps.step (divsteps.init f g)) <> 0%Z).
  { apply Hnz. lia. }
  assert (Hfi : Z.Odd (divsteps.f (Nat.iter m divsteps.step (divsteps.init f g)))).
  { apply f_odd_iter. cbn [divsteps.f]. exact Hf. }
  assert (Hfnz : divsteps.f (Nat.iter m divsteps.step (divsteps.init f g)) <> 0%Z).
  { destruct Hfi as [k Hk]. lia. }
  rewrite Hi in HW.
  pose proof (lattice_neg1 _ _ _ (scale_pos u m Hu) Hfnz Hg HW) as HL.
  assert (Hmul := Qmult_le_compat_r _ _ _ (Qlt_le_weak _ _ s_lt_1)
    (Qlt_le_weak _ _ (scale_pos u m Hu))).
  rewrite Qmult_1_l,(Qmult_comm s (u*s^(Z.of_nat m))) in Hmul.
  rewrite Hi.
  assert (Eoff : delta_offset (-1) = 0%Z) by (vm_compute; reflexivity).
  rewrite Eoff,Z.add_0_r.
  eapply Qle_trans; eauto.
Qed.

Lemma iteration_size_bound : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%nat ->
    divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) <> 0%Z) ->
  C <= u*s^(Z.of_nat m +
    delta_offset (i (Nat.iter m divsteps.step (divsteps.init f g)))).
Proof.
  induction m as [|m IH]; intros f g u Hu Hf H Hnz.
  - apply iteration_size_bound_nonneg; try assumption.
    change (0 <= i (divsteps.init f g))%Z. rewrite init_i. lia.
  - pose proof (i_iter_cases m (divsteps.init f g)) as Hrec.
    destruct (Z.lt_trichotomy
      (i (Nat.iter (S m) divsteps.step (divsteps.init f g))) 0)
      as [Hneg|[Hzero|Hpos]].
    + destruct (Z.eq_dec
        (i (Nat.iter (S m) divsteps.step (divsteps.init f g))) (-1)) as [Heq|Hne].
      * apply iteration_size_bound_neg1; assumption.
      * assert (Hneg' : (i (Nat.iter (S m) divsteps.step (divsteps.init f g)) < -1)%Z) by lia.
        pose proof (delta_offset_step_negative m _ _ Hrec Hneg') as Eexp.
        rewrite Eexp. apply IH; try assumption.
        intros k Hk. apply Hnz. lia.
    + apply iteration_size_bound_nonneg; try assumption; lia.
    + apply iteration_size_bound_nonneg; try assumption; lia.
Qed.

Lemma delta_offset_nonneg : forall i, (0 <= delta_offset i)%Z.
Proof.
  intros i. unfold delta_offset. destruct (i <? 0)%Z eqn:E.
  - apply Z.le_max_l.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma Qpower_nonneg_exp_le_one : forall a, (0 <= a)%Z ->
  0 < s^a /\ s^a <= 1.
Proof.
  intros a Ha. split; [apply Qpower_0_lt; exact s_pos|].
  replace a with (Z.of_nat (Z.to_nat a)) by (apply Z2Nat.id; exact Ha).
  apply Qpower_nat_le_one; apply Qlt_le_weak.
  - exact s_pos.
  - exact s_lt_1.
Qed.

Lemma iteration_size_bound_simplified : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%nat ->
    divsteps.g (Nat.iter k divsteps.step (divsteps.init f g)) <> 0%Z) ->
  C <= u*s^(Z.of_nat m).
Proof.
  intros m f g u Hu Hf H Hnz.
  pose proof (iteration_size_bound m f g u Hu Hf H Hnz) as Hfull.
  set (i := i (Nat.iter m divsteps.step (divsteps.init f g))) in *.
  assert (Hoi := delta_offset_nonneg i).
  pose proof (Qpower_nonneg_exp_le_one _ Hoi) as Hoff.
  assert (Ep : s^(Z.of_nat m + delta_offset i) ==
    s^(Z.of_nat m)*s^(delta_offset i)).
  { apply Qpower_plus. apply s_nonzero. }
  rewrite Ep in Hfull.
  assert (Hscale0 : 0 <= u*s^(Z.of_nat m)).
  { apply Qlt_le_weak. apply scale_pos. exact Hu. }
  assert (Hmul := Qmult_le_compat_r _ _ _ (proj2 Hoff) Hscale0).
  assert (E1 : s^(delta_offset i)*(u*s^(Z.of_nat m)) ==
    u*(s^(Z.of_nat m)*s^(delta_offset i))) by ring.
  assert (E2 : 1*(u*s^(Z.of_nat m)) ==
    u*s^(Z.of_nat m)) by ring.
  rewrite E1,E2 in Hmul. eapply Qle_trans; eauto.
Qed.
