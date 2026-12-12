(* Kernel checks for the mechanically generated exact rational certificates. *)
Require Import List QArith.
Require Import divsteps_cert divsteps_data.

Lemma initial_checked :
  check_hull s initial_exponent initial_matrix
    initial_hull H1 initial_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_neg1_even_checked :
  check_hull s h1_neg1_even_exponent h1_neg1_even_matrix
    H1 H1 h1_neg1_even_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_neg1_odd_checked :
  check_hull s h1_neg1_odd_exponent h1_neg1_odd_matrix
    H1 H1 h1_neg1_odd_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_neg2_ee_checked :
  check_hull s h1_neg2_ee_exponent h1_neg2_ee_matrix
    H1 H1 h1_neg2_ee_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_neg2_eo_checked :
  check_hull s h1_neg2_eo_exponent h1_neg2_eo_matrix
    H1 H1 h1_neg2_eo_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_neg2_oe_checked :
  check_hull s h1_neg2_oe_exponent h1_neg2_oe_matrix
    H1 H1 h1_neg2_oe_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_neg2_oo_checked :
  check_hull s h1_neg2_oo_exponent h1_neg2_oo_matrix
    H1 H1 h1_neg2_oo_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_eighth_plus_checked :
  check_hull s h1_eighth_plus_exponent h1_eighth_plus_matrix
    H1 H1 h1_eighth_plus_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_eighth_minus_checked :
  check_hull s h1_eighth_minus_exponent h1_eighth_minus_matrix
    H1 H1 h1_eighth_minus_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_shear_plus_checked :
  check_hull s h1_shear_plus_exponent h1_shear_plus_matrix
    H1 H1 h1_shear_plus_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_shear_minus_checked :
  check_hull s h1_shear_minus_exponent h1_shear_minus_matrix
    H1 H1 h1_shear_minus_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma outer_checked :
  check_hull s outer_exponent outer_matrix
    H1 Houter outer_certificates = true.
Proof. vm_compute. reflexivity. Qed.

Lemma H1_zero_ok : zero_ok H1 = true.
Proof. vm_compute. reflexivity. Qed.
