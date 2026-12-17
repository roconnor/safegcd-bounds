Require Import ZArith NArith QArith Qpower Lqa Lra Field Psatz.
Require Import hddivsteps_def hddivsteps hddivsteps_cert hddivsteps_w.
Local Open Scope Z_scope.
Local Open Scope Q_scope.

Lemma db_s1_exact : s^(1%Z) <= s.
Proof. rewrite Qpower_1_r. apply Qle_refl. Qed.

Lemma dyadic_upper_square : forall a (n : Z) u,
  0 < a -> a^n <= u -> a^(2*n) <= u*u.
Proof.
  intros a n u Ha H. assert (Hp : 0 <= a^n) by (apply Qpower_0_le; lra).
  assert (Hne : ~a==0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Ha).
  replace (2*n)%Z with (n+n)%Z by ring. rewrite Qpower_plus by exact Hne.
  apply Qmult_le_compat_nonneg; split; assumption.
Qed.

Lemma dyadic_upper_mul : forall a (n : Z) u (m : Z) v,
  0 < a -> a^n <= u -> a^m <= v -> a^(n+m) <= u*v.
Proof.
  intros a n u m v Ha Hn Hm.
  assert (Hne : ~a==0) by (apply Qnot_eq_sym,Qlt_not_eq; exact Ha).
  rewrite Qpower_plus by exact Hne.
  assert (Hp : 0 <= a^n) by (apply Qpower_0_le; lra).
  assert (Hq : 0 <= a^m) by (apply Qpower_0_le; lra).
  apply Qmult_le_compat_nonneg; split; assumption.
Qed.

Lemma dyadic_upper_square_mul : forall a (n : Z) u, 0 < a ->
  a^n <= u -> a^(2*n+1) <= u*u*a.
Proof.
  intros a n u Ha H.
  assert (Hs := dyadic_upper_square a n u Ha H).
  assert (Ha1 : a^(1%Z) <= a) by (rewrite Qpower_1_r; apply Qle_refl).
  apply (dyadic_upper_mul a (2*n)%Z (u*u) 1%Z a Ha Hs Ha1).
Qed.

Lemma dyadic_lower_square : forall a (n : Z) l,
  0 <= l -> l <= a^n -> l*l <= a^(2*n).
Proof.
  intros a n l Hl H. assert (Hp : 0 <= a^n) by lra.
  replace (2*n)%Z with (n*2)%Z by ring. rewrite Qpower_mult.
  change (2%Z) with (Z.of_N (N.succ 1%N)). rewrite !Qpower_N_succ.
  cbn [Z.of_N]. ring_simplify.
  apply Qmult_le_compat_nonneg; split; assumption.
Qed.

Lemma dyadic_square_eq : forall a (n : Z) u,
  a^n == u -> u*u == a^(2*n).
Proof.
  intros a n u H. rewrite <- H.
  replace (2*n)%Z with (n*2)%Z by ring.
  rewrite Qpower_mult.
  change (2%Z) with (Z.of_N (N.succ 1%N)).
  rewrite !Qpower_N_succ. cbn [Z.of_N]. ring.
Qed.

Lemma Qpower_N_mul : forall a (m n:N),
  (a^(Z.of_N m))^(Z.of_N n) == a^(Z.of_N (m*n)).
Proof. intros a m n. rewrite N2Z.inj_mul. symmetry. apply Qpower_mult. Qed.

Lemma Qpower_N_exp_le : forall a (m n:N), ~ a == 0 -> 0 <= a -> a <= 1 ->
  (Z.of_N m <= Z.of_N n)%Z -> a^(Z.of_N n) <= a^(Z.of_N m).
Proof.
  intros a m n Ha0 Ha Ha1 Hmn. apply N2Z.inj_le in Hmn.
  replace n with (m+(n-m))%N at 1 by lia.
  rewrite Qpower_N_add by exact Ha0.
  assert (Hp0 : 0 <= a^(Z.of_N m)) by (apply Qpower_0_le; exact Ha).
  assert (Hp1 : a^(Z.of_N (n-m)) <= 1) by (apply Qpower_N_le_one; assumption).
  assert (Hmul := Qmult_le_compat_r _ _ _ Hp1 Hp0). rewrite Qmult_1_l in Hmul.
  rewrite (Qmult_comm (a^(Z.of_N m)) (a^(Z.of_N (n-m)))). exact Hmul.
Qed.

Lemma Qpower_N_raise_le : forall x a (k d b n:N), ~ a == 0 -> 0 <= a -> a <= 1 -> 0 <= x ->
  x^(Z.of_N k)*a^(Z.of_N d) <= 1 ->
  (Z.of_N d*Z.of_N b+1 <= Z.of_N k*Z.of_N n)%Z ->
  (x^(Z.of_N b)*a^(Z.of_N n))^(Z.of_N k) <= a.
Proof.
  intros x a k d b n Ha0 Ha Ha1 Hx HC Hbn.
  assert (HC0 : 0 <= x^(Z.of_N k)*a^(Z.of_N d)) by (apply Qmult_le_0_compat; apply Qpower_0_le; assumption).
  rewrite <- (N2Z.inj_mul d b) in Hbn. change (1%Z) with (Z.of_N 1%N) in Hbn.
  rewrite <- (N2Z.inj_add (d*b) 1%N), <- (N2Z.inj_mul k n) in Hbn.
  assert (Hexp := Qpower_N_exp_le a (d*b+1)%N (k*n)%N Ha0 Ha Ha1 Hbn).
  rewrite Qmult_power, !Qpower_N_mul. replace (b*k)%N with (k*b)%N by lia. replace (n*k)%N with (k*n)%N by lia.
  eapply Qle_trans.
  - apply Qmult_le_compat_nonneg.
    + split; [apply Qpower_0_le; exact Hx|apply Qle_refl].
    + split; [apply Qpower_0_le; exact Ha|exact Hexp].
  - rewrite (Qpower_N_add a (d*b)%N 1%N Ha0). cbn [Z.of_N].
    rewrite Qpower_1_r, Qmult_assoc. rewrite <- (Qpower_N_mul x k b), <- (Qpower_N_mul a d b), <- Qmult_power.
    assert (Hcb := Qpower_N_le_one (x^(Z.of_N k)*a^(Z.of_N d)) b HC0 HC).
    assert (Hmul := Qmult_le_compat_r _ _ a Hcb Ha). rewrite Qmult_1_l in Hmul. exact Hmul.
Qed.

Definition du1 : Q := (13654054118080180745#18446744073709551616).
Lemma du1_bound : s^(1%Z) <= du1.
Proof.
  rewrite Qpower_1_r. vm_compute. discriminate.
Qed.

Definition du2 : Q := (1263320461286501729#2305843009213693952).
Lemma du2_bound : s^(2%Z) <= du2.
Proof.
  assert (H := dyadic_upper_square s 1 du1 s_pos du1_bound).
  assert (E : (2*1)%Z = 2%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(2%Z) <= du1*du1) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du4 : Q := (2768581523595359795#9223372036854775808).
Lemma du4_bound : s^(4%Z) <= du4.
Proof.
  assert (H := dyadic_upper_square s 2 du2 s_pos du2_bound).
  assert (E : (2*2)%Z = 4%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(4%Z) <= du2*du2) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du9 : Q := (4921038809019800311#73786976294838206464).
Lemma du9_bound : s^(9%Z) <= du9.
Proof.
  assert (H := dyadic_upper_square_mul s 4 du4 s_pos du4_bound).
  assert (E : (2*4+1)%Z = 9%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(9%Z) <= du4*du4*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du18 : Q := (21004572178690539517#4722366482869645213696).
Lemma du18_bound : s^(18%Z) <= du18.
Proof.
  assert (H := dyadic_upper_square s 9 du9 s_pos du9_bound).
  assert (E : (2*9)%Z = 18%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(18%Z) <= du9*du9) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du36 : Q := (11958534542651651687#604462909807314587353088).
Lemma du36_bound : s^(36%Z) <= du36.
Proof.
  assert (H := dyadic_upper_square s 18 du18 s_pos du18_bound).
  assert (E : (2*18)%Z = 36%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(36%Z) <= du18*du18) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du73 : Q := (2869115976928549935#9903520314283042199192993792).
Lemma du73_bound : s^(73%Z) <= du73.
Proof.
  assert (H := dyadic_upper_square_mul s 36 du36 s_pos du36_bound).
  assert (E : (2*36+1)%Z = 73%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(73%Z) <= du36*du36*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du147 : Q := (10569838726763234247#170141183460469231731687303715884105728).
Lemma du147_bound : s^(147%Z) <= du147.
Proof.
  assert (H := dyadic_upper_square_mul s 73 du73 s_pos du73_bound).
  assert (E : (2*73+1)%Z = 147%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(147%Z) <= du73*du73*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du294 : Q := (24225736588173345607#6277101735386680763835789423207666416102355444464034512896).
Lemma du294_bound : s^(294%Z) <= du294.
Proof.
  assert (H := dyadic_upper_square s 147 du147 s_pos du147_bound).
  assert (E : (2*147)%Z = 294%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(294%Z) <= du147*du147) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du589 : Q := (23549199903136194655#2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576).
Lemma du589_bound : s^(589%Z) <= du589.
Proof.
  assert (H := dyadic_upper_square_mul s 294 du294 s_pos du294_bound).
  assert (E : (2*294+1)%Z = 589%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(589%Z) <= du294*du294*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du1179 : Q := (22252278539221854403#247330401473104534060502521019647190035131349101211839914063056092897225106531867170316401061243044989597671426016139339351365034306751209967546155101893167916606772148699136).
Lemma du1179_bound : s^(1179%Z) <= du1179.
Proof.
  assert (H := dyadic_upper_square_mul s 589 du589 s_pos du589_bound).
  assert (E : (2*589+1)%Z = 1179%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(1179%Z) <= du589*du589*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du2359 : Q := (19868777661480639827#3316158518186977171087283760642741158699936149735704467159471849921418683482035763477878926564345847729145083728966646356210626353328840324989147544629059746554141479347263264595425816446455256534872353644097455203319930608430165174159005378955830171087831965898486080345430665055936553487340789901656166618033483630075818541056).
Lemma du2359_bound : s^(2359%Z) <= du2359.
Proof.
  assert (H := dyadic_upper_square_mul s 1179 du1179 s_pos du1179_bound).
  assert (E : (2*1179+1)%Z = 2359%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(2359%Z) <= du1179*du1179*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du4718 : Q := (21400433820946162711#596143540225991923146302416688458341289203474674553062792993127033853365765018588197722567551977295508215323031793155057153946025631943349443566464703583960364782216884718655637955371883889285523680681542682622992485998454422254346205188269982058330848165814218528432304958458516472675321199923576436128746194040030388187813654706961312852788047760914640519973439182188222756017424664821230981616162111762973371192278908910941031147045555738506834254728517124812756790583181174762115337827697771072593076558961853936203969690859453400618497370766001868317217344149071638768630396860838478405181466899321747678290733613480879657473540096).
Lemma du4718_bound : s^(4718%Z) <= du4718.
Proof.
  assert (H := dyadic_upper_square s 2359 du2359 s_pos du2359_bound).
  assert (E : (2*2359)%Z = 4718%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(4718%Z) <= du2359*du2359) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition du9437 : Q := (4594172925574147519#4816393602214054671400079219792789590421400327097834632273247573090060824216238362993945781402334300676722973513938207343194814762262212254641949004161994562358008418035881342672242130861514753407139793842530987243471900405588103834403396945975357789428477680408785876310547120599697861494472467714181425202547112178604098804799933322722553712107423846692156861531140448414614559463715395193702707934780013339682953420968297297161645344682916901742597916973536297254503959513561712975442704954213228395712176076770603990497818283077103866366766204821783685241204992544357657454894060293423310218866844896570688858784238558187436485108722587287836978686776572947414817306590540716407651468172828179612030369460510102657582713173684531685646131029962150953633866771410066340186955192047405236831598802972726552393335699098844875776045914153271770591950672218034294785553024865098388547825198599655849288079025081507052822997249470763880778125014754568395405145716436066360197401096136801332482831356484636885526983895610287350000716200775749222425430941413270115609153655588760983507888018102536991776513055271172884472849216407563458918908040842009843466975582644277783967712013997739042100193792873431359009218933527717103259753945606864506444520095744).
Lemma du9437_bound : s^(9437%Z) <= du9437.
Proof.
  assert (H := dyadic_upper_square_mul s 4718 du4718 s_pos du4718_bound).
  change (s^(9437%Z) <= du4718*du4718*s) in H.
  eapply Qle_trans; [exact H|]. vm_compute. discriminate.
Qed.

Definition dt1 : Q := (2#1).
Lemma dt1_eq : dt1 == (2:Q)^(1%Z).
Proof.
  rewrite Qpower_1_r. reflexivity.
Qed.

Definition dt2 : Q := (4#1).
Lemma dt2_eq : dt2 == (2:Q)^(2%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 1 dt1 dt1_eq).
  assert (E : (2*1)%Z = 2%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt4 : Q := (16#1).
Lemma dt4_eq : dt4 == (2:Q)^(4%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 2 dt2 dt2_eq).
  assert (E : (2*2)%Z = 4%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt8 : Q := (256#1).
Lemma dt8_eq : dt8 == (2:Q)^(8%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 4 dt4 dt4_eq).
  assert (E : (2*4)%Z = 8%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt16 : Q := (65536#1).
Lemma dt16_eq : dt16 == (2:Q)^(16%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 8 dt8 dt8_eq).
  assert (E : (2*8)%Z = 16%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt32 : Q := (4294967296#1).
Lemma dt32_eq : dt32 == (2:Q)^(32%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 16 dt16 dt16_eq).
  assert (E : (2*16)%Z = 32%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt64 : Q := (18446744073709551616#1).
Lemma dt64_eq : dt64 == (2:Q)^(64%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 32 dt32 dt32_eq).
  assert (E : (2*32)%Z = 64%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt128 : Q := (340282366920938463463374607431768211456#1).
Lemma dt128_eq : dt128 == (2:Q)^(128%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 64 dt64 dt64_eq).
  assert (E : (2*64)%Z = 128%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt256 : Q := (115792089237316195423570985008687907853269984665640564039457584007913129639936#1).
Lemma dt256_eq : dt256 == (2:Q)^(256%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 128 dt128 dt128_eq).
  assert (E : (2*128)%Z = 256%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt512 : Q := (13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096#1).
Lemma dt512_eq : dt512 == (2:Q)^(512%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 256 dt256 dt256_eq).
  assert (E : (2*256)%Z = 512%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt1024 : Q := (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216#1).
Lemma dt1024_eq : dt1024 == (2:Q)^(1024%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 512 dt512 dt512_eq).
  assert (E : (2*512)%Z = 1024%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt2048 : Q := (32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521914333389668342420684974786564569494856176035326322058077805659331026192708460314150258592864177116725943603718461857357598351152301645904403697613233287231227125684710820209725157101726931323469678542580656697935045997268352998638215525166389437335543602135433229604645318478604952148193555853611059596230656#1).
Lemma dt2048_eq : dt2048 == (2:Q)^(2048%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 1024 dt1024 dt1024_eq).
  assert (E : (2*1024)%Z = 2048%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Definition dt4096 : Q := (1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365277945956976543709998340361590134383718314428070011855946226376318839397712745672334684344586617496807908705803704071284048740118609114467977783598029006686938976881787785946905630190260940599579453432823469303026696443059025015972399867714215541693835559885291486318237914434496734087811872639496475100189041349008417061675093668333850551032972088269550769983616369411933015213796825837188091833656751221318492846368125550225998300412344784862595674492194617023806505913245610825731835380087608622102834270197698202313169017678006675195485079921636419370285375124784014907159135459982790513399611551794271106831134090584272884279791554849782954323534517065223269061394905987693002122963395687782878948440616007412945674919823050571642377154816321380631045902916136926708342856440730447899971901781465763473223850267253059899795996090799469201774624817718449867455659250178329070473119433165550807568221846571746373296884912819520317457002440926616910874148385078411929804522981857338977648103126085903001302413467189726673216491511131602920781738033436090243804708340403154190336#1).
Lemma dt4096_eq : dt4096 == (2:Q)^(4096%Z).
Proof.
  assert (H := dyadic_square_eq (2:Q) 2048 dt2048 dt2048_eq).
  assert (E : (2*2048)%Z = 4096%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  eapply Qeq_trans; [|exact H]. vm_compute. reflexivity.
Qed.

Lemma db_contract : (2:Q)^(4096%Z)*s^(9437%Z) <= 1.
Proof.
  assert (Hp : 0 < (2:Q)^(4096%Z)) by (apply Qpower_0_lt; lra).
  assert (Hp' : 0 < dt4096) by (rewrite dt4096_eq; exact Hp).
  assert (H := Qmult_le_compat_r _ _ _ du9437_bound (Qlt_le_weak _ _ Hp')).
  rewrite (Qmult_comm (s^(9437%Z)) dt4096) in H.
  rewrite (Qmult_comm du9437 dt4096) in H.
  rewrite <- dt4096_eq.
  assert (Hbound : dt4096 * du9437 <= 1) by (vm_compute; discriminate).
  exact (Qle_trans _ _ _ H Hbound).
Qed.

Lemma dr_pos : 0 < dr.
Proof. vm_compute. reflexivity. Qed.

Definition dl1 : Q := (8388391#8388608).
Lemma dl1_bound : dl1 <= dr^(1%Z).
Proof.
  rewrite Qpower_1_r. apply Qle_refl.
Qed.

Definition dl2 : Q := (70365103568881#70368744177664).
Lemma dl2_bound : dl2 <= dr^(2%Z).
Proof.
  assert (H := dyadic_lower_square dr 1 dl1 (ltac:(vm_compute; discriminate)) dl1_bound).
  assert (E : (2*1)%Z = 2%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl1*dl1 <= dr^(2%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl4 : Q := (18444835395587048095#18446744073709551616).
Lemma dl4_bound : dl4 <= dr^(4%Z).
Proof.
  assert (H := dyadic_lower_square dr 2 dl2 (ltac:(vm_compute; discriminate)) dl2_bound).
  assert (E : (2*2)%Z = 4%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl2*dl2 <= dr^(4%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl8 : Q := (9221463457477399361#9223372036854775808).
Lemma dl8_bound : dl8 <= dr^(8%Z).
Proof.
  assert (H := dyadic_lower_square dr 4 dl4 (ltac:(vm_compute; discriminate)) dl4_bound).
  assert (E : (2*4)%Z = 8%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl4*dl4 <= dr^(8%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl16 : Q := (9219555273039663773#9223372036854775808).
Lemma dl16_bound : dl16 <= dr^(16%Z).
Proof.
  assert (H := dyadic_lower_square dr 8 dl8 (ltac:(vm_compute; discriminate)) dl8_bound).
  assert (E : (2*8)%Z = 16%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl8*dl8 <= dr^(16%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl32 : Q := (36862960354624939491#36893488147419103232).
Lemma dl32_bound : dl32 <= dr^(32%Z).
Proof.
  assert (H := dyadic_lower_square dr 16 dl16 (ltac:(vm_compute; discriminate)) dl16_bound).
  assert (E : (2*16)%Z = 32%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl16*dl16 <= dr^(32%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl64 : Q := (36832457822281323541#36893488147419103232).
Lemma dl64_bound : dl64 <= dr^(64%Z).
Proof.
  assert (H := dyadic_lower_square dr 32 dl32 (ltac:(vm_compute; discriminate)) dl32_bound).
  assert (E : (2*32)%Z = 64%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl32*dl32 <= dr^(64%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl128 : Q := (36771528455355235299#36893488147419103232).
Lemma dl128_bound : dl128 <= dr^(128%Z).
Proof.
  assert (H := dyadic_lower_square dr 64 dl64 (ltac:(vm_compute; discriminate)) dl64_bound).
  assert (E : (2*64)%Z = 128%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl64*dl64 <= dr^(128%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl256 : Q := (2290623245523867555#2305843009213693952).
Lemma dl256_bound : dl256 <= dr^(256%Z).
Proof.
  assert (H := dyadic_lower_square dr 128 dl128 (ltac:(vm_compute; discriminate)) dl128_bound).
  assert (E : (2*128)%Z = 256%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl128*dl128 <= dr^(256%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl512 : Q := (18204031521551118723#18446744073709551616).
Lemma dl512_bound : dl512 <= dr^(512%Z).
Proof.
  assert (H := dyadic_lower_square dr 256 dl256 (ltac:(vm_compute; discriminate)) dl256_bound).
  assert (E : (2*256)%Z = 512%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl256*dl256 <= dr^(512%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl1024 : Q := (2245564056680345463#2305843009213693952).
Lemma dl1024_bound : dl1024 <= dr^(1024%Z).
Proof.
  assert (H := dyadic_lower_square dr 512 dl512 (ltac:(vm_compute; discriminate)) dl512_bound).
  assert (E : (2*512)%Z = 1024%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl512*dl512 <= dr^(1024%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl2048 : Q := (17494887249498331555#18446744073709551616).
Lemma dl2048_bound : dl2048 <= dr^(2048%Z).
Proof.
  assert (H := dyadic_lower_square dr 1024 dl1024 (ltac:(vm_compute; discriminate)) dl1024_bound).
  assert (E : (2*1024)%Z = 2048%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl1024*dl1024 <= dr^(2048%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Definition dl4096 : Q := (33184292973292155933#36893488147419103232).
Lemma dl4096_bound : dl4096 <= dr^(4096%Z).
Proof.
  assert (H := dyadic_lower_square dr 2048 dl2048 (ltac:(vm_compute; discriminate)) dl2048_bound).
  assert (E : (2*2048)%Z = 4096%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (dl2048*dl2048 <= dr^(4096%Z)) in H.
  eapply Qle_trans; [|exact H]. vm_compute. discriminate.
Qed.

Lemma db_root : s <= dr^(4096%Z).
Proof. eapply Qle_trans; [|exact dl4096_bound]. vm_compute. discriminate. Qed.

Lemma db_bits_power_bound : forall (b n : N), (9437 * Z.of_N b + 1 <= 4096 * Z.of_N n)%Z -> (2:Q)^(Z.of_N b)*s^(Z.of_N n) <= dr.
Proof.
  intros b n Hbn. assert (Hs0 : 0 <= s) by (vm_compute; discriminate).
  assert (Hs1 : s <= 1) by (vm_compute; discriminate).
  assert (Hsne : ~ s == 0) by (vm_compute; discriminate).
  assert (Hx : 0 <= (2:Q)) by lra.
  assert (Hraise := Qpower_N_raise_le (2:Q) s 4096%N 9437%N b n Hsne Hs0 Hs1 Hx db_contract Hbn).
  apply (Qpower_N_root_le _ _ 4095%N).
  - apply Qmult_le_0_compat; apply Qpower_0_le; [exact Hx|exact Hs0].
  - vm_compute; discriminate.
  - eapply Qle_trans; [exact Hraise|exact db_root].
Qed.

Theorem hddivsteps_gcd_bits : forall (b : Z) (n : N),
  (9437 * b + 1 <= 4096 * Z.of_N n)%Z ->
  forall (f g : Z), Z.Odd f -> (f <= 2^b)%Z -> (0 <= g <= f)%Z ->
  let st := N.iter n hddivsteps.step (hddivsteps.init f g) in
  Znumtheory.Zis_gcd f g (hddivsteps.f st) /\ hddivsteps.g st = 0%Z.
Proof.
  intros b n Hbn f g Hodd HfM Hgf st.
  assert (Hb0 : (0 <= b)%Z).
  { destruct (Z.lt_ge_cases b 0) as [Hb|Hb]; [|lia].
    rewrite (Z.pow_neg_r 2 b Hb) in HfM.
    assert (Hfpos : (0 < f)%Z) by (destruct Hodd as [k Hk]; lia).
    lia. }
  assert (HM : (0 < 2^b)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hscale := db_bits_power_bound (Z.to_N b) n).
  rewrite Z2N.id in Hscale by exact Hb0.
  specialize (Hscale Hbn).
  rewrite <- (Zpower_Qpower 2 b Hb0) in Hscale.
  unfold st. apply (hddivsteps_gcd f g (2^b) n); assumption.
Qed.

Check hddivsteps_gcd_bits.
Print Assumptions hddivsteps_gcd_bits.
