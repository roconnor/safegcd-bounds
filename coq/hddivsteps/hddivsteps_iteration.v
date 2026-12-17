Require Import List ZArith NArith QArith Qpower Lqa Lra Field Psatz.
Require Import hddivsteps_def hddivsteps_cert hddivsteps_lattice hddivsteps_instances hddivsteps_data hddivsteps_w hddivsteps_w_cases.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Definition i (st : hddivsteps.State) : Z :=
  (hddivsteps.delta st - 1) / 2.

Definition delta_offset (i : Z) : Z :=
  if i <? 0 then -i-1 else i.

Lemma i_of_delta : forall st (k:Z),
  hddivsteps.delta st = (2*k+1)%Z -> i st = k.
Proof.
  intros st k H. unfold i. rewrite H.
  replace (2*k+1-1)%Z with (k*2)%Z by ring.
  apply Z.div_mul. lia.
Qed.

Lemma delta_odd_step : forall st,
  Z.Odd (hddivsteps.delta st) -> Z.Odd (hddivsteps.delta (hddivsteps.step st)).
Proof.
  intros st [k Hk]. unfold hddivsteps.step.
  cbn -[Z.ltb Z.add Z.sub]. destruct (Z.even (hddivsteps.g st)) eqn:Hg.
  - exists (k+1)%Z. change ((INC + hddivsteps.delta st)%Z = (2*(k+1)+1)%Z).
    rewrite Hk. unfold INC. ring.
  - destruct (0 <? hddivsteps.delta st) eqn:Hd.
    + exists (-k)%Z. change ((INC - hddivsteps.delta st)%Z = (2*(-k)+1)%Z).
      rewrite Hk. unfold INC. ring.
    + exists (k+1)%Z. change ((INC + hddivsteps.delta st)%Z = (2*(k+1)+1)%Z).
      rewrite Hk. unfold INC. ring.
Qed.

Lemma f_odd_iter : forall n st,
  Z.Odd (hddivsteps.f st) -> Z.Odd (hddivsteps.f (N.iter n hddivsteps.step st)).
Proof.
  intros n st Hf. apply N.iter_invariant.
  - intros x Hx. apply hddivsteps.odd_step. exact Hx.
  - exact Hf.
Qed.

Lemma delta_odd_iter : forall n st,
  Z.Odd (hddivsteps.delta st) ->
  Z.Odd (hddivsteps.delta (N.iter n hddivsteps.step st)).
Proof.
  intros n st Hd. apply N.iter_invariant.
  - intros x Hx. apply delta_odd_step. exact Hx.
  - exact Hd.
Qed.

Lemma i_step_even : forall st,
  Z.Odd (hddivsteps.delta st) -> Z.even (hddivsteps.g st) = true ->
  i (hddivsteps.step st) = (1 + i st)%Z.
Proof.
  intros st [k Hk] Hg. pose proof (i_of_delta st k Hk) as Hi.
  assert (Hnext : hddivsteps.delta (hddivsteps.step st) = (2*(1+k)+1)%Z).
  { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg.
    change ((INC + hddivsteps.delta st)%Z = (2*(1+k)+1)%Z).
    rewrite Hk. unfold INC. ring. }
  rewrite (i_of_delta _ _ Hnext). lia.
Qed.

Lemma i_step_odd_pos : forall st,
  Z.Odd (hddivsteps.delta st) -> Z.even (hddivsteps.g st) = false ->
  (0 <? hddivsteps.delta st) = true ->
  i (hddivsteps.step st) = (- i st)%Z.
Proof.
  intros st [k Hk] Hg Hd. pose proof (i_of_delta st k Hk) as Hi.
  assert (Hnext : hddivsteps.delta (hddivsteps.step st) = (2*(-k)+1)%Z).
  { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hd.
    change ((INC - hddivsteps.delta st)%Z = (2*(-k)+1)%Z).
    rewrite Hk. unfold INC. ring. }
  rewrite (i_of_delta _ _ Hnext). lia.
Qed.

Lemma i_step_odd_neg : forall st,
  Z.Odd (hddivsteps.delta st) -> Z.even (hddivsteps.g st) = false ->
  (0 <? hddivsteps.delta st) = false ->
  i (hddivsteps.step st) = (1 + i st)%Z.
Proof.
  intros st [k Hk] Hg Hd. pose proof (i_of_delta st k Hk) as Hi.
  assert (Hnext : hddivsteps.delta (hddivsteps.step st) = (2*(1+k)+1)%Z).
  { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hd.
    change ((INC + hddivsteps.delta st)%Z = (2*(1+k)+1)%Z).
    rewrite Hk. unfold INC. ring. }
  rewrite (i_of_delta _ _ Hnext). lia.
Qed.

Lemma delta_positive_iff : forall st,
  Z.Odd (hddivsteps.delta st) -> ((0 < hddivsteps.delta st)%Z <-> (0 <= i st)%Z).
Proof.
  intros st [k Hk]. rewrite (i_of_delta st k Hk). lia.
Qed.

Lemma init_i : forall f g, i (hddivsteps.init f g) = 0%Z.
Proof. intros. apply (i_of_delta _ 0). reflexivity. Qed.

Lemma inject_half : forall z, Z.Even z ->
  inject_Z (z/2) == inject_Z z/(2:Q).
Proof.
  intros z [k ->]. replace (2*k)%Z with (k*2)%Z by ring.
  rewrite Z.div_mul by lia. rewrite inject_Z_mult.
  change (inject_Z 2) with (2:Q). field.
Qed.

Lemma Q_unit_step : forall z u n, (0 < u)%Q ->
  inject_Z z/(u*s^(Z.of_N (N.succ n))) ==
  (inject_Z z/(u*s^(Z.of_N n)))/s.
Proof.
  intros z u n Hu. rewrite Qpower_N_succ.
  assert (Hunz : ~ u == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hu).
  assert (Hsp : 0 < s^(Z.of_N n)) by (apply Qpower_0_lt; exact s_pos).
  assert (Hsnz : ~ s^(Z.of_N n) == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hsp).
  field. repeat split; try assumption; apply s_nonzero.
Qed.

Lemma Q_half_step : forall z u n, (0 < u)%Q -> Z.Even z ->
  inject_Z (z/2)/(u*s^(Z.of_N (N.succ n))) ==
  (inject_Z z/(u*s^(Z.of_N n)))/(2*s).
Proof.
  intros z u n Hu Hz. rewrite inject_half by exact Hz.
  rewrite Qpower_N_succ.
  assert (Hunz : ~ u == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hu).
  assert (Hsp : 0 < s^(Z.of_N n)) by (apply Qpower_0_lt; exact s_pos).
  assert (Hsnz : ~ s^(Z.of_N n) == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hsp).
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
  - destruct (i =? -2)%Z.
    + eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
    + destruct (i <? -2)%Z.
      * eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
      * eapply hull_proper; [| |exact HW]; rewrite ?Ex, ?Ey; reflexivity.
Qed.

Lemma checked_transition0 : forall i x y, W i x y ->
  W (1+i) (x/s) (y/(2*s)).
Proof.
  exact (W_transition0 h1_neg1_even_sound h1_neg2_ee_sound h1_neg2_oe_sound
    h1_shear_plus_sound h1_shear_minus_sound).
Qed.

Lemma checked_transition1 : forall i x y, W i x y ->
  if (i <? 0)%Z then W (1+i) (x/s) ((y+x)/(2*s))
  else W (-i) (y/s) ((y-x)/(2*s)).
Proof.
  exact (W_transition1 h1_odd_sound h1_neg1_odd_sound h1_neg2_eo_sound
    h1_neg2_oo_sound h1_shear_plus_sound h1_shear_minus_sound).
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
  Z.Odd (hddivsteps.f st) -> Z.Odd (hddivsteps.delta st) ->
  W (i st)
    (inject_Z (hddivsteps.f st)/(u*s^(Z.of_N n)))
    (inject_Z (hddivsteps.g st)/(u*s^(Z.of_N n))) ->
  W (i (hddivsteps.step st))
    (inject_Z (hddivsteps.f (hddivsteps.step st))/(u*s^(Z.of_N (N.succ n))))
    (inject_Z (hddivsteps.g (hddivsteps.step st))/(u*s^(Z.of_N (N.succ n)))).
Proof.
  intros n st u Hu Hf Hd HW. destruct (Z.even (hddivsteps.g st)) eqn:Hg.
  - assert (Ei := i_step_even st Hd Hg).
    assert (Ef : hddivsteps.f (hddivsteps.step st) = hddivsteps.f st).
    { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg. reflexivity. }
    assert (Eg : hddivsteps.g (hddivsteps.step st) = (hddivsteps.g st/2)%Z).
    { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg. reflexivity. }
    rewrite Ei,Ef,Eg.
    pose proof (checked_transition0 _ _ _ HW) as HWt.
    eapply W_proper; [| |exact HWt].
    + symmetry. apply Q_unit_step. exact Hu.
    + symmetry. apply Q_half_step; [exact Hu|]. rewrite <- Z.even_spec. exact Hg.
  - destruct (0 <? hddivsteps.delta st) eqn:Hdpos.
    + assert (Ei := i_step_odd_pos st Hd Hg Hdpos).
      assert (Ef : hddivsteps.f (hddivsteps.step st) = hddivsteps.g st).
      { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      assert (Eg : hddivsteps.g (hddivsteps.step st) = ((hddivsteps.g st-hddivsteps.f st)/2)%Z).
      { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      rewrite Ei,Ef,Eg.
      pose proof (checked_transition1 _ _ _ HW) as HWt.
      assert (Hi : (0 <= i st)%Z).
      { apply Z.ltb_lt in Hdpos. apply (proj1 (delta_positive_iff st Hd)). exact Hdpos. }
      assert (Esign : (i st <? 0)%Z = false) by (apply Z.ltb_ge; exact Hi).
      rewrite Esign in HWt. eapply W_proper; [| |exact HWt].
      * symmetry. apply Q_unit_step. exact Hu.
      * assert (Ehalf := Q_half_step (hddivsteps.g st-hddivsteps.f st) u n Hu
          (odd_sub_even _ _ Hf Hg)).
        unfold Z.sub in Ehalf. rewrite inject_Z_plus,inject_Z_opp,Q_add_div,Q_opp_div in Ehalf. symmetry. unfold Qminus,Z.sub. exact Ehalf.
    + assert (Ei := i_step_odd_neg st Hd Hg Hdpos).
      assert (Ef : hddivsteps.f (hddivsteps.step st) = hddivsteps.f st).
      { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      assert (Eg : hddivsteps.g (hddivsteps.step st) = ((hddivsteps.g st+hddivsteps.f st)/2)%Z).
      { unfold hddivsteps.step. cbn -[Z.ltb Z.add Z.sub]. rewrite Hg,Hdpos. reflexivity. }
      rewrite Ei,Ef,Eg.
      pose proof (checked_transition1 _ _ _ HW) as HWt.
      assert (Hi : (i st < 0)%Z).
      { apply Z.ltb_ge in Hdpos.
        destruct (Z.lt_trichotomy (i st) 0) as [Hlt|[Heq|Hgt]]; [exact Hlt| |];
          assert (Hle : (0 <= i st)%Z) by lia;
          apply (proj2 (delta_positive_iff st Hd)) in Hle; lia. }
      assert (Esign : (i st <? 0)%Z = true) by (apply Z.ltb_lt; exact Hi).
      rewrite Esign in HWt. eapply W_proper; [| |exact HWt].
      * symmetry. apply Q_unit_step. exact Hu.
      * assert (Ehalf := Q_half_step (hddivsteps.g st+hddivsteps.f st) u n Hu
          (odd_add_even _ _ Hf Hg)).
        rewrite inject_Z_plus,Q_add_div in Ehalf. symmetry. exact Ehalf.
Qed.

Lemma stability_iter : forall n st u, (0 < u)%Q ->
  Z.Odd (hddivsteps.f st) -> Z.Odd (hddivsteps.delta st) ->
  W (i st) (inject_Z (hddivsteps.f st)/u) (inject_Z (hddivsteps.g st)/u) ->
  W (i (N.iter n hddivsteps.step st))
    (inject_Z (hddivsteps.f (N.iter n hddivsteps.step st))/(u*s^(Z.of_N n)))
    (inject_Z (hddivsteps.g (N.iter n hddivsteps.step st))/(u*s^(Z.of_N n))).
Proof.
  induction n using N.peano_ind; intros st u Hu Hf Hd HW.
  - simpl. eapply W_proper; [| |exact HW]; rewrite Qmult_1_r; reflexivity.
  - rewrite N.iter_succ. apply stability_step; try assumption.
    + apply f_odd_iter. exact Hf.
    + apply delta_odd_iter. exact Hd.
    + apply IHn; assumption.
Qed.

Lemma iteration_stability : forall n f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  W (i (N.iter n hddivsteps.step (hddivsteps.init f g)))
    (inject_Z (hddivsteps.f (N.iter n hddivsteps.step (hddivsteps.init f g)))/
      (u*s^(Z.of_N n)))
    (inject_Z (hddivsteps.g (N.iter n hddivsteps.step (hddivsteps.init f g)))/
      (u*s^(Z.of_N n))).
Proof.
  intros n f g u Hu Hf H. apply stability_iter.
  - exact Hu.
  - cbn [hddivsteps.f]. exact Hf.
  - exists 0%Z. reflexivity.
  - rewrite init_i. cbn -[Qpower].
    eapply hull_proper; [| |exact H]; rewrite Qpower_0_r; ring.
Qed.

Lemma init_delta_odd : forall f g, Z.Odd (hddivsteps.delta (hddivsteps.init f g)).
Proof. intros. exists 0%Z. reflexivity. Qed.

Lemma inject_Z_pos : forall z, (0 < z)%Z -> 0 < inject_Z z.
Proof.
  intros z Hz. change (inject_Z 0 < inject_Z z). rewrite <- Zlt_Qlt. exact Hz.
Qed.

Lemma scale_pos : forall u n, (0 < u)%Q ->
  0 < u*s^(Z.of_N n).
Proof.
  intros u n Hu. apply Qmult_lt_0_compat.
  - exact Hu.
  - apply Qpower_0_lt. exact s_pos.
Qed.

Lemma delta_offset_step_negative : forall m i j,
  (j = (1+i)%Z \/ j = (-i)%Z) -> (j < 0)%Z ->
  (Z.of_N (N.succ m) + delta_offset j = Z.of_N m + delta_offset i)%Z.
Proof.
  intros m i j [Hj|Hj] Hneg; subst j; unfold delta_offset.
  - assert (Ej : (1+i <? 0)%Z = true) by (apply Z.ltb_lt; exact Hneg).
    assert (Ei : (i <? 0)%Z = true) by (apply Z.ltb_lt; lia).
    rewrite Ej,Ei,N2Z.inj_succ. lia.
  - assert (Ej : (-i <? 0)%Z = true) by (apply Z.ltb_lt; exact Hneg).
    assert (Ei : (i <? 0)%Z = false) by (apply Z.ltb_ge; lia).
    rewrite Ej,Ei,N2Z.inj_succ. lia.
Qed.

Lemma i_iter_cases : forall n st, Z.Odd (hddivsteps.delta st) ->
  i (N.iter (N.succ n) hddivsteps.step st) = (1+i (N.iter n hddivsteps.step st))%Z \/
  i (N.iter (N.succ n) hddivsteps.step st) = (-i (N.iter n hddivsteps.step st))%Z.
Proof.
  intros n st Hd. rewrite N.iter_succ.
  assert (Hdn := delta_odd_iter n st Hd).
  destruct (Z.even (hddivsteps.g (N.iter n hddivsteps.step st))) eqn:Hg.
  - left. apply i_step_even; assumption.
  - destruct (0 <? hddivsteps.delta (N.iter n hddivsteps.step st)) eqn:Hdpos.
    + right. apply i_step_odd_pos; assumption.
    + left. apply i_step_odd_neg; assumption.
Qed.

Lemma iteration_size_bound_nonneg : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%N ->
    hddivsteps.g (N.iter k hddivsteps.step (hddivsteps.init f g)) <> 0%Z) ->
  (0 <= i (N.iter m hddivsteps.step (hddivsteps.init f g)))%Z ->
  C < u*s^(Z.of_N m +
    delta_offset (i (N.iter m hddivsteps.step (hddivsteps.init f g)))).
Proof.
  intros m f g u Hu Hf H Hnz Hi.
  pose proof (iteration_stability m f g u Hu Hf H) as HW.
  assert (Hg : hddivsteps.g (N.iter m hddivsteps.step (hddivsteps.init f g)) <> 0%Z).
  { apply Hnz. lia. }
  pose proof (lattice _ _ _ _ Hi (scale_pos u m Hu) Hg HW) as HL.
  unfold delta_offset. rewrite (proj2 (Z.ltb_ge _ _) Hi).
  assert (Ep : s^(Z.of_N m + i (N.iter m hddivsteps.step (hddivsteps.init f g))) ==
    s^(Z.of_N m)*s^(i (N.iter m hddivsteps.step (hddivsteps.init f g)))).
  { apply Qpower_plus. apply s_nonzero. }
  rewrite Ep.
  assert (E : u*(s^(Z.of_N m)*
    s^(i (N.iter m hddivsteps.step (hddivsteps.init f g)))) ==
    (u*s^(Z.of_N m))*
    s^(i (N.iter m hddivsteps.step (hddivsteps.init f g)))) by ring.
  rewrite E. exact HL.
Qed.

Lemma iteration_size_bound : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%N ->
    hddivsteps.g (N.iter k hddivsteps.step (hddivsteps.init f g)) <> 0%Z) ->
  C < u*s^(Z.of_N m +
    delta_offset (i (N.iter m hddivsteps.step (hddivsteps.init f g)))).
Proof.
  induction m using N.peano_ind; intros f g u Hu Hf H Hnz.
  - apply iteration_size_bound_nonneg; try assumption.
    change (0 <= i (hddivsteps.init f g))%Z. rewrite init_i. lia.
  - pose proof (i_iter_cases m (hddivsteps.init f g)
      (init_delta_odd f g)) as Hrec.
    destruct (Z.lt_trichotomy
      (i (N.iter (N.succ m) hddivsteps.step (hddivsteps.init f g))) 0)
      as [Hneg|[Hzero|Hpos]].
    + pose proof (delta_offset_step_negative m _ _ Hrec Hneg) as Eexp.
      rewrite Eexp. apply IHm; try assumption.
      intros k Hk. apply Hnz. lia.
    + apply iteration_size_bound_nonneg; try assumption; lia.
    + apply iteration_size_bound_nonneg; try assumption; lia.
Qed.

Lemma delta_offset_nonneg : forall i, (0 <= delta_offset i)%Z.
Proof.
  intros i. unfold delta_offset. destruct (i <? 0)%Z eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. lia.
Qed.

Lemma Qpower_nonneg_exp_le_one : forall a, (0 <= a)%Z ->
  0 < s^a /\ s^a <= 1.
Proof.
  intros a Ha. split; [apply Qpower_0_lt; exact s_pos|].
  replace a with (Z.of_N (Z.to_N a)) by (apply Z2N.id; exact Ha).
  apply Qpower_N_le_one; apply Qlt_le_weak.
  - exact s_pos.
  - exact s_lt_1.
Qed.

Lemma iteration_size_bound_simplified : forall m f g u, (0 < u)%Q -> Z.Odd f ->
  hull H1 (inject_Z f/u) (inject_Z g/u) ->
  (forall k, (k <= m)%N ->
    hddivsteps.g (N.iter k hddivsteps.step (hddivsteps.init f g)) <> 0%Z) ->
  C < u*s^(Z.of_N m).
Proof.
  intros m f g u Hu Hf H Hnz.
  pose proof (iteration_size_bound m f g u Hu Hf H Hnz) as Hfull.
  set (i := i (N.iter m hddivsteps.step (hddivsteps.init f g))) in *.
  assert (Hoi := delta_offset_nonneg i).
  pose proof (Qpower_nonneg_exp_le_one _ Hoi) as Hoff.
  assert (Ep : s^(Z.of_N m + delta_offset i) ==
    s^(Z.of_N m)*s^(delta_offset i)).
  { apply Qpower_plus. apply s_nonzero. }
  rewrite Ep in Hfull.
  assert (Hscale0 : 0 <= u*s^(Z.of_N m)).
  { apply Qlt_le_weak. apply scale_pos. exact Hu. }
  assert (Hmul := Qmult_le_compat_r _ _ _ (proj2 Hoff) Hscale0).
  assert (E1 : s^(delta_offset i)*(u*s^(Z.of_N m)) ==
    u*(s^(Z.of_N m)*s^(delta_offset i))) by ring.
  assert (E2 : 1*(u*s^(Z.of_N m)) ==
    u*s^(Z.of_N m)) by ring.
  rewrite E1,E2 in Hmul. eapply Qlt_le_trans; eauto.
Qed.
