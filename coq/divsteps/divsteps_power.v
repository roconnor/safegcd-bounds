Require Import ZArith NArith QArith Qpower Lqa Lra Field Psatz.
Require Import divsteps_def divsteps divsteps_cert divsteps_w.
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

Definition du1 : Q := (28874688273397579776#36893488147419103232).
Lemma du1_bound : s^(1%Z) <= du1.
Proof. rewrite Qpower_1_r. unfold du1,s. apply Z.leb_le; vm_compute; reflexivity. Qed.

Definition du2 : Q := (22598774600937504768#36893488147419103232).
Lemma du2_bound : s^(2%Z) <= du2.
Proof.
  assert (H := dyadic_upper_square s 1 du1 s_pos du1_bound).
  assert (E : ((2*1))%Z = 2%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(2%Z) <= du1*du1) in H.
  eapply Qle_trans; [exact H|]. unfold du2,du1,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du5 : Q := (21667941020559218340#73786976294838206464).
Lemma du5_bound : s^(5%Z) <= du5.
Proof.
  assert (H := dyadic_upper_square_mul s 2 du2 s_pos du2_bound).
  assert (E : ((2*2+1))%Z = 5%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(5%Z) <= du2*du2*s) in H.
  eapply Qle_trans; [exact H|]. unfold du5,du2,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du11 : Q := (19919716502893537552#295147905179352825856).
Lemma du11_bound : s^(11%Z) <= du11.
Proof.
  assert (H := dyadic_upper_square_mul s 5 du5 s_pos du5_bound).
  assert (E : ((2*5+1))%Z = 11%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(11%Z) <= du5*du5*s) in H.
  eapply Qle_trans; [exact H|]. unfold du11,du5,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du22 : Q := (21510305773752492676#4722366482869645213696).
Lemma du22_bound : s^(22%Z) <= du22.
Proof.
  assert (H := dyadic_upper_square s 11 du11 s_pos du11_bound).
  assert (E : ((2*11))%Z = 22%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(22%Z) <= du11*du11) in H.
  eapply Qle_trans; [exact H|]. unfold du22,du11,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du45 : Q := (19630937109984670206#1208925819614629174706176).
Lemma du45_bound : s^(45%Z) <= du45.
Proof.
  assert (H := dyadic_upper_square_mul s 22 du22 s_pos du22_bound).
  assert (E : ((2*22+1))%Z = 45%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(45%Z) <= du22*du22*s) in H.
  eapply Qle_trans; [exact H|]. unfold du45,du22,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du90 : Q := (20891149694292716317#79228162514264337593543950336).
Lemma du90_bound : s^(90%Z) <= du90.
Proof.
  assert (H := dyadic_upper_square s 45 du45 s_pos du45_bound).
  assert (E : ((2*45))%Z = 90%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(90%Z) <= du45*du45) in H.
  eapply Qle_trans; [exact H|]. unfold du90,du45,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du181 : Q := (18517081825334117165#340282366920938463463374607431768211456).
Lemma du181_bound : s^(181%Z) <= du181.
Proof.
  assert (H := dyadic_upper_square_mul s 90 du90 s_pos du90_bound).
  assert (E : ((2*90+1))%Z = 181%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(181%Z) <= du90*du90*s) in H.
  eapply Qle_trans; [exact H|]. unfold du181,du90,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du362 : Q := (18587687776012338484#6277101735386680763835789423207666416102355444464034512896).
Lemma du362_bound : s^(362%Z) <= du362.
Proof.
  assert (H := dyadic_upper_square s 181 du181 s_pos du181_bound).
  assert (E : ((2*181))%Z = 362%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(362%Z) <= du181*du181) in H.
  eapply Qle_trans; [exact H|]. unfold du362,du181,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du724 : Q := (18729708369019492447#2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576).
Lemma du724_bound : s^(724%Z) <= du724.
Proof.
  assert (H := dyadic_upper_square s 362 du362 s_pos du362_bound).
  assert (E : ((2*362))%Z = 724%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(724%Z) <= du362*du362) in H.
  eapply Qle_trans; [exact H|]. unfold du724,du362,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du1448 : Q := (19017013202263949652#247330401473104534060502521019647190035131349101211839914063056092897225106531867170316401061243044989597671426016139339351365034306751209967546155101893167916606772148699136).
Lemma du1448_bound : s^(1448%Z) <= du1448.
Proof.
  assert (H := dyadic_upper_square s 724 du724 s_pos du724_bound).
  assert (E : ((2*724))%Z = 1448%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(1448%Z) <= du724*du724) in H.
  eapply Qle_trans; [exact H|]. unfold du1448,du724,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du2896 : Q := (19604911831053333873#3316158518186977171087283760642741158699936149735704467159471849921418683482035763477878926564345847729145083728966646356210626353328840324989147544629059746554141479347263264595425816446455256534872353644097455203319930608430165174159005378955830171087831965898486080345430665055936553487340789901656166618033483630075818541056).
Lemma du2896_bound : s^(2896%Z) <= du2896.
Proof.
  assert (H := dyadic_upper_square s 1448 du1448 s_pos du1448_bound).
  assert (E : ((2*1448))%Z = 2896%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(2896%Z) <= du1448*du1448) in H.
  eapply Qle_trans; [exact H|]. unfold du2896,du1448,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du5792 : Q := (20835794456061076004#596143540225991923146302416688458341289203474674553062792993127033853365765018588197722567551977295508215323031793155057153946025631943349443566464703583960364782216884718655637955371883889285523680681542682622992485998454422254346205188269982058330848165814218528432304958458516472675321199923576436128746194040030388187813654706961312852788047760914640519973439182188222756017424664821230981616162111762973371192278908910941031147045555738506834254728517124812756790583181174762115337827697771072593076558961853936203969690859453400618497370766001868317217344149071638768630396860838478405181466899321747678290733613480879657473540096).
Lemma du5792_bound : s^(5792%Z) <= du5792.
Proof.
  assert (H := dyadic_upper_square s 2896 du2896 s_pos du2896_bound).
  assert (E : ((2*2896))%Z = 5792%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(5792%Z) <= du2896*du2896) in H.
  eapply Qle_trans; [exact H|]. unfold du5792,du2896,s. apply Z.leb_le; vm_compute; reflexivity.
Qed.

Definition du11585 : Q := (36838164962729752966#38531148817712437371200633758342316723371202616782677058185980584720486593729906903951566251218674405413783788111505658745558518098097698037135592033295956498864067344287050741377937046892118027257118350740247897947775203244704830675227175567802862315427821443270287010484376964797582891955779741713451401620376897428832790438399466581780429696859390773537254892249123587316916475709723161549621663478240106717463627367746378377293162757463335213940783335788290378036031676108493703803541639633705827165697408614164831923982546264616830930934129638574269481929639940354861259639152482347386481750934759172565510870273908465499491880869780698302695829494212583579318538452724325731261211745382625436896242955684080821260661705389476253485169048239697207629070934171280530721495641536379241894652790423781812419146685592790759006208367313226174164735605377744274358284424198920787108382601588797246794304632200652056422583977995766111046225000118036547163241165731488530881579208769094410659862650851877095084215871164882298800005729606205993779403447531306160924873229244710087868063104144820295934212104442169383075782793731260507671351264326736078747735804661154222271741696111981912336801550342987450872073751468221736826078031564854916051556160765952).
Lemma du11585_bound : s^(11585%Z) <= du11585.
Proof.
  assert (H := dyadic_upper_square_mul s 5792 du5792 s_pos du5792_bound).
  assert (E : ((2*5792+1))%Z = 11585%Z) by (vm_compute; reflexivity).
  rewrite E in H.
  change (s^(11585%Z) <= du5792*du5792*s) in H.
  eapply Qle_trans; [exact H|]. unfold du11585,du5792,s. apply Z.leb_le; vm_compute; reflexivity.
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

Lemma db_contract_lt : (2:Q)^(4096%Z)*s^(11585%Z) < 1.
Proof.
  assert (Hp : 0 < (2:Q)^(4096%Z)) by (apply Qpower_0_lt; lra).
  assert (Hp' : 0 < dt4096) by (rewrite dt4096_eq; exact Hp).
  assert (H := Qmult_le_compat_r _ _ _ du11585_bound (Qlt_le_weak _ _ Hp')).
  rewrite (Qmult_comm (s^(11585%Z)) dt4096) in H.
  rewrite (Qmult_comm du11585 dt4096) in H.
  rewrite <- dt4096_eq.
  assert (Hbound : dt4096 * du11585 < 1) by (unfold dt4096,du11585; vm_compute; reflexivity).
  exact (Qle_lt_trans _ _ _ H Hbound).
Qed.

Lemma db_contract : (2:Q)^(4096%Z)*s^(11585%Z) <= 1.
Proof. apply Qlt_le_weak. exact db_contract_lt. Qed.

Lemma dr_pos : 0 < dr.
Proof. vm_compute. reflexivity. Qed.

Lemma db_bits_power_bound_lt : forall (b n : N),
  (11585 * Z.of_N b + 1 <= 4096 * Z.of_N n)%Z ->
  (2:Q)^(Z.of_N b)*s^(Z.of_N n) < dr.
Proof.
  intros b n Hbn. assert (Hs0 : 0 <= s) by (vm_compute; discriminate).
  assert (Hs1 : s <= 1) by (vm_compute; discriminate).
  assert (Hsne : ~ s == 0) by (vm_compute; discriminate).
  assert (Hx : 0 <= (2:Q)) by lra.
  assert (Hraise := Qpower_N_raise_le (2:Q) s 4096%N 11585%N b n
    Hsne Hs0 Hs1 Hx db_contract Hbn).
  assert (Hpowlt : ((2:Q)^(Z.of_N b)*s^(Z.of_N n))^(Z.of_N 4096) < 1).
  { eapply Qle_lt_trans; [exact Hraise|exact s_lt_1]. }
  change ((2:Q)^(Z.of_N b)*s^(Z.of_N n) < 1).
  destruct (Qlt_le_dec ((2:Q)^(Z.of_N b)*s^(Z.of_N n)) 1) as [Hlt|Hge]; [exact Hlt|].
  assert (Hpowge := Qpower_N_base_le 1
    ((2:Q)^(Z.of_N b)*s^(Z.of_N n)) 4096%N (ltac:(lra)) Hge).
  rewrite Qpower_one in Hpowge. lra.
Qed.

Lemma db_bits_power_bound : forall (b n : N),
  (11585 * Z.of_N b + 1 <= 4096 * Z.of_N n)%Z ->
  (2:Q)^(Z.of_N b)*s^(Z.of_N n) <= dr.
Proof. intros b n Hbn. apply Qlt_le_weak. exact (db_bits_power_bound_lt b n Hbn). Qed.

Theorem divsteps_gcd_bits : forall (b : Z) (n : N),
  (11585 * b + 1 <= 4096 * Z.of_N n)%Z ->
  forall (f g : Z), Z.Odd f -> (f <= 2^b)%Z -> (0 <= g <= f)%Z ->
  let st := N.iter n divsteps.step (divsteps.init f g) in
  Znumtheory.Zis_gcd f g (divsteps.f st) /\ divsteps.g st = 0%Z.
Proof.
  intros b n Hbn f g Hodd HfM Hgf st.
  assert (Hb0 : (0 <= b)%Z).
  { destruct (Z.lt_ge_cases b 0) as [Hb|Hb]; [|lia].
    rewrite (Z.pow_neg_r 2 b Hb) in HfM.
    assert (Hfpos : (0 < f)%Z) by (destruct Hodd as [k Hk]; lia).
    lia. }
  assert (HM : (0 < 2^b)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hscale := db_bits_power_bound_lt (Z.to_N b) n).
  rewrite Z2N.id in Hscale by exact Hb0.
  specialize (Hscale Hbn).
  rewrite <- (Zpower_Qpower 2 b Hb0) in Hscale.
  unfold st. apply (divsteps_gcd f g (2^b) n); assumption.
Qed.

Check divsteps_gcd_bits.
Print Assumptions divsteps_gcd_bits.
