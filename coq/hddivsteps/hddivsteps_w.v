Require Import List ZArith NArith QArith Qpower Lqa Lra Field Psatz.
Require Import hddivsteps_cert hddivsteps_data.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Lemma Qpower_N_succ : forall a (n:N),
  a^(Z.of_N (N.succ n)) == a * a^(Z.of_N n).
Proof.
  intros a n. destruct (Qeq_dec a 0) as [Hz|Ha].
  - rewrite Hz, !Qpower_0 by lia. ring.
  - replace (Z.of_N (N.succ n)) with (1+Z.of_N n)%Z by (rewrite N2Z.inj_succ; ring).
    rewrite (Qpower_plus a 1 (Z.of_N n) Ha), Qpower_1_r. reflexivity.
Qed.

Lemma Qpower_N_add : forall a (n m:N), ~ a == 0 ->
  a^(Z.of_N (n+m)) == a^(Z.of_N n) * a^(Z.of_N m).
Proof.
  intros a n m Ha. rewrite N2Z.inj_add. apply Qpower_plus; exact Ha.
Qed.

Lemma Qpower_add2 : forall a m, ~ a == 0 ->
  a^(m+2) == a^m * a^2.
Proof. intros. apply Qpower_plus; assumption. Qed.

Lemma Qpower_one : forall z, (1:Q)^z == 1.
Proof.
  intros [|p|p].
  - apply Qpower_0_r.
  - apply Qpower_positive_1.
  - cbn [Qpower]. rewrite Qpower_positive_1. reflexivity.
Qed.

Lemma Qpower_N_base_le : forall a b (n:N),
  0 <= a -> a <= b -> a^(Z.of_N n) <= b^(Z.of_N n).
Proof.
  intros a b n Ha Hab. induction n using N.peano_ind.
  - rewrite !Qpower_0_r. apply Qle_refl.
  - assert (Ha' : 0 <= a^(Z.of_N n)) by (apply Qpower_0_le; exact Ha).
    assert (Hb : 0 <= b^(Z.of_N n)) by (apply Qpower_0_le; lra).
    rewrite (Qpower_N_succ a n), (Qpower_N_succ b n).
    apply (Qmult_le_compat_nonneg a b _ _ (conj Ha Hab) (conj Ha' IHn)).
Qed.

Lemma Qpower_N_base_lt : forall a b (n:N),
  0 <= a -> a < b -> a^(Z.of_N (N.succ n)) < b^(Z.of_N (N.succ n)).
Proof.
  intros a b n Ha Hab. induction n using N.peano_ind.
  - change (a^(1:Z) < b^(1:Z)). rewrite !Qpower_1_r. exact Hab.
  - assert (Hb : 0 < b) by lra.
    rewrite (Qpower_N_succ a (N.succ n)), (Qpower_N_succ b (N.succ n)).
    assert (Hpa : 0 <= a^(Z.of_N (N.succ n))) by (apply Qpower_0_le; exact Ha).
    assert (Hpb : 0 < b^(Z.of_N (N.succ n))) by (apply Qpower_0_lt; exact Hb).
    apply (Qmult_lt_compat_nonneg a b _ _ (conj Ha Hab) (conj Hpa IHn)).
Qed.

Lemma Qpower_N_root_le : forall a b (n:N),
  0 <= a -> 0 <= b ->
  a^(Z.of_N (N.succ n)) <= b^(Z.of_N (N.succ n)) -> a <= b.
Proof.
  intros a b n Ha Hb H.
  destruct (Qlt_le_dec b a) as [Hlt|Hle]; [|exact Hle].
  assert (Hpow := Qpower_N_base_lt b a n Hb Hlt).
  lra.
Qed.

Lemma Qpower_N_le_one : forall a (n:N),
  0 <= a -> a <= 1 -> a^(Z.of_N n) <= 1.
Proof.
  intros a n Ha Ha1.
  assert (H := Qpower_N_base_le a 1 n Ha Ha1).
  rewrite Qpower_one in H. exact H.
Qed.

Lemma Qpower_N_pos : forall a (n:N), 0 < a -> 0 < a^(Z.of_N n).
Proof. intros. apply Qpower_0_lt. assumption. Qed.

Definition W (i : Z) (x y : Q) : Prop :=
  if (i =? -1)%Z then
    hull H1 ((x-2*y)*s^2) (2*x*s^2) \/
    hull H1 ((x-4*y)*s^4) (4*x*s^4) \/
    hull H1 ((3*x-4*y)*s^4) (4*x*s^4)
  else if (i =? -2)%Z then hull H1 ((x-2*y)*s^3) (4*x*s^3)
  else if (i <? -2)%Z then
    hull H1 ((x-2*y)*s^(1-i)) (x*s^(1-i)/(2^i))
  else hull H1 (x*s^i) (y*(2*s)^i).

Lemma H1_zero_ok_w : zero_ok H1 = true.
Proof. vm_compute; reflexivity. Qed.

Section WTransitions.

Variable H1_odd : forall x y, hull H1 x y ->
  hull H1 ((0*x+1*y)/s^1) (((-1#2)*x+(1#2)*y)/s^1).

Variable H1_neg1_even : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#2)*y)/s^3) (((-1#4)*x+(1#8)*y)/s^3).

Variable H1_neg1_odd : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#2)*y)/s^3) (((-1#4)*x+(3#8)*y)/s^3).

Variable H1_neg2_ee : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(1#32)*y)/s^5).

Variable H1_neg2_eo : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(5#32)*y)/s^5).

Variable H1_neg2_oe : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(3#32)*y)/s^5).

Variable H1_neg2_oo : forall x y, hull H1 x y ->
  hull H1 ((0*x+(1#4)*y)/s^5) (((-1#8)*x+(7#32)*y)/s^5).

Variable H1_shear_plus : forall x y, hull H1 x y ->
  hull H1 (((1#2)*x+(1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2).

Variable H1_shear_minus : forall x y, hull H1 x y ->
  hull H1 (((1#2)*x+(-1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2).

Lemma two_power_add2 : forall m, (2:Q)^(m+2) == 4*(2:Q)^m.
Proof.
  intros m. assert (H2 : ~ (2:Q) == 0) by (intros H; vm_compute in H; discriminate).
  rewrite (Qpower_plus 2 m 2 H2).
  change ((2:Q)^2) with 4. exact (Qmult_comm ((2:Q)^m) 4).
Qed.

Lemma interpolate_plus : forall x y m, (2 <= m)%Z ->
  hull H1 x y ->
  hull H1 (((1#2)*x+(1/(2^(m+2)))*y)/s^2)
    ((0*x+(1#2)*y)/s^2).
Proof.
  intros x y m Hm H.
  set (t := (1#2)-2/(2^m)).
  assert (Hp : 0 < (2:Q)^m) by (apply Qpower_0_lt; lra).
  assert (Hp4 : 4 <= (2:Q)^m).
  { assert (H2 : (1:Q) <= 2) by lra.
    assert (Hle := Qpower_le_compat_l 2 2 m Hm H2).
    change ((2:Q)^2) with 4 in Hle. exact Hle. }
  assert (Hfrac0 : 0 <= 2/(2^m)).
  { apply Qle_shift_div_l; [exact Hp|lra]. }
  assert (Hfrac : 2/(2^m) <= 1#2).
  { apply Qle_shift_div_r; [exact Hp|lra]. }
  assert (Ht0 : 0 <= t) by (unfold t; lra).
  assert (Ht1 : t <= 1) by (unfold t; lra).
  assert (Hp2 : 0 < s^2) by (apply Qpower_0_lt; exact s_pos).
  assert (Hpm : ~ (2:Q)^m == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hp).
  assert (Hc := hull_convex H1
    (((1#2)*x+(1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2)
    (((1#2)*x+(-1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2) t
    (H1_shear_plus x y H) (H1_shear_minus x y H) Ht0 Ht1).
  eapply hull_proper with
    (x0 := (1-t)*(((1#2)*x+(1#16)*y)/s^2) +
           t*(((1#2)*x+(-1#16)*y)/s^2))
    (y0 := (1-t)*((0*x+(1#2)*y)/s^2) +
           t*((0*x+(1#2)*y)/s^2)).
  - unfold t. rewrite two_power_add2. field; try assumption.
    repeat split; try assumption; apply s_nonzero.
  - ring.
  - exact Hc.
Qed.

Lemma interpolate_minus : forall x y m, (2 <= m)%Z ->
  hull H1 x y ->
  hull H1 (((1#2)*x+(-1/(2^(m+2)))*y)/s^2)
    ((0*x+(1#2)*y)/s^2).
Proof.
  intros x y m Hm H.
  set (t := (1#2)-2/(2^m)).
  assert (Hp : 0 < (2:Q)^m) by (apply Qpower_0_lt; lra).
  assert (Hp4 : 4 <= (2:Q)^m).
  { assert (H2 : (1:Q) <= 2) by lra.
    assert (Hle := Qpower_le_compat_l 2 2 m Hm H2).
    change ((2:Q)^2) with 4 in Hle. exact Hle. }
  assert (Hfrac0 : 0 <= 2/(2^m)).
  { apply Qle_shift_div_l; [exact Hp|lra]. }
  assert (Hfrac : 2/(2^m) <= 1#2).
  { apply Qle_shift_div_r; [exact Hp|lra]. }
  assert (Ht0 : 0 <= t) by (unfold t; lra).
  assert (Ht1 : t <= 1) by (unfold t; lra).
  assert (Hp2 : 0 < s^2) by (apply Qpower_0_lt; exact s_pos).
  assert (Hpm : ~ (2:Q)^m == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hp).
  assert (Hc := hull_convex H1
    (((1#2)*x+(-1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2)
    (((1#2)*x+(1#16)*y)/s^2) ((0*x+(1#2)*y)/s^2) t
    (H1_shear_minus x y H) (H1_shear_plus x y H) Ht0 Ht1).
  eapply hull_proper with
    (x0 := (1-t)*(((1#2)*x+(-1#16)*y)/s^2) +
           t*(((1#2)*x+(1#16)*y)/s^2))
    (y0 := (1-t)*((0*x+(1#2)*y)/s^2) +
           t*((0*x+(1#2)*y)/s^2)).
  - unfold t. rewrite two_power_add2. field; try assumption.
    repeat split; try assumption; apply s_nonzero.
  - ring.
  - exact Hc.
Qed.

Lemma W_even_neg1 : forall x y,
  W (-1) x y -> W (1+(-1)) (x/s) (y/(2*s)).
Proof.
  intros x y HW. replace (1+(-1))%Z with 0%Z by lia.
  cbn -[Qpower] in HW |- *.
  destruct HW as [HW|[HW|HW]].
  - assert (Hc := H1_neg1_even ((x-2*y)*s^2) (2*x*s^2) HW).
    eapply (hull_proper H1); [| | exact Hc];
      field; repeat split; try apply s_nonzero;
      intros H; vm_compute in H; discriminate.
  - assert (Hc := H1_neg2_ee ((x-4*y)*s^4) (4*x*s^4) HW).
    eapply (hull_proper H1); [| | exact Hc];
      field; repeat split; try apply s_nonzero;
      intros H; vm_compute in H; discriminate.
  - assert (Hc := H1_neg2_oe ((3*x-4*y)*s^4) (4*x*s^4) HW).
    eapply (hull_proper H1); [| | exact Hc];
      field; repeat split; try apply s_nonzero;
      intros H; vm_compute in H; discriminate.
Qed.

Lemma two_neg2 : (2:Q)^(-2) == 1#4.
Proof. vm_compute; reflexivity. Qed.

Lemma two_neg3 : (2:Q)^(-3) == 1#8.
Proof. vm_compute; reflexivity. Qed.

Lemma s_two : s^2 == s*s.
Proof.
  replace (2%Z) with (1+1)%Z by lia.
  rewrite (Qpower_plus s 1 1 s_nonzero), Qpower_1_r. reflexivity.
Qed.

Lemma s_three_two : s^3 == s*s^2.
Proof.
  replace (3%Z) with (1+2)%Z by lia.
  rewrite (Qpower_plus s 1 2 s_nonzero), Qpower_1_r. reflexivity.
Qed.

Lemma s_four_two : s^4 == s^2*s^2.
Proof.
  replace (4%Z) with (2+2)%Z by lia.
  rewrite (Qpower_plus s 2 2 s_nonzero). reflexivity.
Qed.

Lemma s_four_three : s^4 == s*s^3.
Proof.
  replace (4%Z) with (1+3)%Z by lia.
  rewrite (Qpower_plus s 1 3 s_nonzero), Qpower_1_r. reflexivity.
Qed.

Lemma two_s_three : (2*s)^3 == (2*s)*(2*s)^2.
Proof.
  assert (Hpos : 0 < 2*s) by (pose proof s_pos; lra).
  assert (Hnz : ~ 2*s == 0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Hpos).
  replace (3%Z) with (1+2)%Z by lia.
  rewrite (Qpower_plus (2*s) 1 2 Hnz), Qpower_1_r. reflexivity.
Qed.

Lemma W_even_neg2 : forall x y,
  W (-2) x y -> W (1+(-2)) (x/s) (y/(2*s)).
Proof.
  intros x y HW. replace (1+(-2))%Z with (-1)%Z by lia.
  cbn -[Qpower] in HW |- *. right; left.
  eapply (hull_proper H1); [| | exact HW];
    rewrite s_four_three; field; repeat split; try apply s_nonzero;
    try apply Qpower_not_0; try apply s_nonzero;
    try (intros H; vm_compute in H; discriminate).
Qed.

Lemma W_even_neg3 : forall x y,
  W (-3) x y -> W (1+(-3)) (x/s) (y/(2*s)).
Proof.
  intros x y HW. replace (1+(-3))%Z with (-2)%Z by lia.
  cbn -[Qpower] in HW |- *.
  set (a := (x-2*y)*s^4).
  set (b := x*s^4/(2^(-3))).
  assert (Hc := H1_shear_plus a b HW).
  eapply (hull_proper H1
    (((1#2)*a+(1#16)*b)/s^2) ((0*a+(1#2)*b)/s^2)).
  - unfold a,b. rewrite s_four_two, s_three_two,
      two_neg3; try rewrite two_neg2. set (S2 := s^2).
    assert (HS2 : ~ S2 == 0) by (unfold S2; apply Qpower_not_0, s_nonzero).
    field; try assumption; repeat split; try apply s_nonzero;
      try (intros H; vm_compute in H; discriminate).
  - unfold a,b. rewrite s_four_two, s_three_two,
      two_neg3; try rewrite two_neg2. set (S2 := s^2).
    assert (HS2 : ~ S2 == 0) by (unfold S2; apply Qpower_not_0, s_nonzero).
    field; repeat split; try apply s_nonzero;
      try (intros H; vm_compute in H; discriminate).
  - exact Hc.
Qed.

Lemma W_odd_neg1 : forall x y,
  W (-1) x y -> W (1+(-1)) (x/s) ((y+x)/(2*s)).
Proof.
  intros x y HW. replace (1+(-1))%Z with 0%Z by lia.
  cbn -[Qpower] in HW |- *.
  destruct HW as [HW|[HW|HW]].
  - assert (Hc := H1_neg1_odd ((x-2*y)*s^2) (2*x*s^2) HW).
    eapply (hull_proper H1); [| | exact Hc];
      field; repeat split; try apply s_nonzero;
      intros H; vm_compute in H; discriminate.
  - assert (Hc := H1_neg2_eo ((x-4*y)*s^4) (4*x*s^4) HW).
    eapply (hull_proper H1); [| | exact Hc];
      field; repeat split; try apply s_nonzero;
      intros H; vm_compute in H; discriminate.
  - assert (Hc := H1_neg2_oo ((3*x-4*y)*s^4) (4*x*s^4) HW).
    eapply (hull_proper H1); [| | exact Hc];
      field; repeat split; try apply s_nonzero;
      intros H; vm_compute in H; discriminate.
Qed.

Lemma W_odd_neg2 : forall x y,
  W (-2) x y -> W (1+(-2)) (x/s) ((y+x)/(2*s)).
Proof.
  intros x y HW. replace (1+(-2))%Z with (-1)%Z by lia.
  cbn -[Qpower] in HW |- *. right; right.
  eapply (hull_proper H1); [| | exact HW];
    rewrite s_four_three; field; repeat split; try apply s_nonzero;
    try apply Qpower_not_0; try apply s_nonzero;
    try (intros H; vm_compute in H; discriminate).
Qed.

Lemma W_odd_neg3 : forall x y,
  W (-3) x y -> W (1+(-3)) (x/s) ((y+x)/(2*s)).
Proof.
  intros x y HW. replace (1+(-3))%Z with (-2)%Z by lia.
  cbn -[Qpower] in HW |- *.
  set (a := (x-2*y)*s^4).
  set (b := x*s^4/(2^(-3))).
  assert (Hc := H1_shear_minus a b HW).
  eapply (hull_proper H1
    (((1#2)*a+(-1#16)*b)/s^2) ((0*a+(1#2)*b)/s^2)).
  - unfold a,b. rewrite s_four_two, s_three_two,
      two_neg3; try rewrite two_neg2. set (S2 := s^2).
    assert (HS2 : ~ S2 == 0) by (unfold S2; apply Qpower_not_0, s_nonzero).
    field; repeat split; try apply s_nonzero;
      try (intros H; vm_compute in H; discriminate).
  - unfold a,b. rewrite s_four_two, s_three_two,
      two_neg3; try rewrite two_neg2. set (S2 := s^2).
    assert (HS2 : ~ S2 == 0) by (unfold S2; apply Qpower_not_0, s_nonzero).
    field; repeat split; try apply s_nonzero;
      try (intros H; vm_compute in H; discriminate).
  - exact Hc.
Qed.

Lemma W_odd_zero : forall x y,
  W 0 x y -> W (-0) (y/s) ((y-x)/(2*s)).
Proof.
  intros x y HW. cbn -[Qpower] in HW |- *.
  assert (HW' : hull H1 x y).
  { eapply (hull_proper H1 (x*s^0) (y*(2*s)^0)).
    - rewrite Qpower_0_r. ring.
    - rewrite Qpower_0_r. ring.
    - exact HW. }
  assert (Hc := H1_odd x y HW').
  eapply (hull_proper H1
    ((0*x+1*y)/s) (((-1#2)*x+(1#2)*y)/s)).
  - rewrite Qpower_0_r.
    field; repeat split; try apply s_nonzero;
      try (intros H; vm_compute in H; discriminate).
  - rewrite Qpower_0_r.
    field; repeat split; try apply s_nonzero;
      try (intros H; vm_compute in H; discriminate).
  - exact Hc.
Qed.

Lemma W_odd_pos1 : forall x y,
  W 1 x y -> W (-1) (y/s) ((y-x)/(2*s)).
Proof.
  intros x y HW. cbn -[Qpower] in HW |- *. left.
  eapply (hull_proper H1); [| | exact HW];
    rewrite s_two, !Qpower_1_r; field; repeat split; try apply s_nonzero;
    try apply Qpower_not_0; try apply s_nonzero;
    try (intros H; vm_compute in H; discriminate).
Qed.

Lemma two_nonzero : ~ (2:Q) == 0.
Proof. intros H; vm_compute in H; discriminate. Qed.

Lemma W_even_large_neg : forall m x y, (2 < m)%Z ->
  W (-m-1) x y -> W (-m) (x/s) (y/(2*s)).
Proof.
  intros m x y Hm HW.
  assert (E1 : ((-m-1 =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (E2 : ((-m-1 =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (EL : ((-m-1 <? -2)%Z = true)) by (apply Z.ltb_lt; lia).
  assert (T1 : ((-m =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (T2 : ((-m =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (TL : ((-m <? -2)%Z = true)) by (apply Z.ltb_lt; lia).
  unfold W in HW |- *. rewrite E1,E2,EL in HW. rewrite T1,T2,TL.
  replace (1-(-m-1))%Z with (m+2)%Z in * by lia.
  replace (1-(-m))%Z with (m+1)%Z by lia.
  replace (-m-1)%Z with (-(m+1))%Z in * by lia.
  set (a := (x-2*y)*s^(m+2)).
  set (b := x*s^(m+2)/(2^(-(m+1)))).
  assert (Hm' : (2 <= m)%Z) by lia.
  assert (Hc := interpolate_plus a b m Hm' HW).
  eapply (hull_proper H1
    (((1#2)*a+(1/(2^(m+2)))*b)/s^2) ((0*a+(1#2)*b)/s^2)).
  - unfold a,b. rewrite !Qpower_opp.
    replace (m+2)%Z with ((m+1)+1)%Z in * by lia.
    try rewrite (Qpower_plus s (m+1) 1 s_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 (m+1) 1 two_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 m 1 two_nonzero), Qpower_1_r.
    set (S := s^(m+1)). set (T := (2:Q)^m).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    assert (HT : ~ T == 0) by (unfold T; apply Qpower_not_0,two_nonzero).
    field; try assumption; repeat split; try assumption; apply s_nonzero.
  - unfold a,b. rewrite !Qpower_opp.
    replace (m+2)%Z with ((m+1)+1)%Z in * by lia.
    try rewrite (Qpower_plus s (m+1) 1 s_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 (m+1) 1 two_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 m 1 two_nonzero), Qpower_1_r.
    set (S := s^(m+1)). set (T := (2:Q)^m).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    assert (HT : ~ T == 0) by (unfold T; apply Qpower_not_0,two_nonzero).
    field; try assumption; repeat split; try assumption; apply s_nonzero.
  - exact Hc.
Qed.

Lemma W_odd_large_neg : forall m x y, (2 < m)%Z ->
  W (-m-1) x y -> W (-m) (x/s) ((y+x)/(2*s)).
Proof.
  intros m x y Hm HW.
  assert (E1 : ((-m-1 =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (E2 : ((-m-1 =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (EL : ((-m-1 <? -2)%Z = true)) by (apply Z.ltb_lt; lia).
  assert (T1 : ((-m =? -1)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (T2 : ((-m =? -2)%Z = false)) by (apply Z.eqb_neq; lia).
  assert (TL : ((-m <? -2)%Z = true)) by (apply Z.ltb_lt; lia).
  unfold W in HW |- *. rewrite E1,E2,EL in HW. rewrite T1,T2,TL.
  replace (1-(-m-1))%Z with (m+2)%Z in * by lia.
  replace (1-(-m))%Z with (m+1)%Z by lia.
  replace (-m-1)%Z with (-(m+1))%Z in * by lia.
  set (a := (x-2*y)*s^(m+2)).
  set (b := x*s^(m+2)/(2^(-(m+1)))).
  assert (Hm' : (2 <= m)%Z) by lia.
  assert (Hc := interpolate_minus a b m Hm' HW).
  eapply (hull_proper H1
    (((1#2)*a+(-1/(2^(m+2)))*b)/s^2) ((0*a+(1#2)*b)/s^2)).
  - unfold a,b. rewrite !Qpower_opp.
    replace (m+2)%Z with ((m+1)+1)%Z in * by lia.
    try rewrite (Qpower_plus s (m+1) 1 s_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 (m+1) 1 two_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 m 1 two_nonzero), Qpower_1_r.
    set (S := s^(m+1)). set (T := (2:Q)^m).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    assert (HT : ~ T == 0) by (unfold T; apply Qpower_not_0,two_nonzero).
    field; try assumption; repeat split; try assumption; apply s_nonzero.
  - unfold a,b. rewrite !Qpower_opp.
    replace (m+2)%Z with ((m+1)+1)%Z in * by lia.
    try rewrite (Qpower_plus s (m+1) 1 s_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 (m+1) 1 two_nonzero), Qpower_1_r.
    try rewrite (Qpower_plus 2 m 1 two_nonzero), Qpower_1_r.
    set (S := s^(m+1)). set (T := (2:Q)^m).
    assert (HS : ~ S == 0) by (unfold S; apply Qpower_not_0,s_nonzero).
    assert (HT : ~ T == 0) by (unfold T; apply Qpower_not_0,two_nonzero).
    field; try assumption; repeat split; try assumption; apply s_nonzero.
  - exact Hc.
Qed.

End WTransitions.
