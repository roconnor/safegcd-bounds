(** The "divsteps" of the safegcd algorithm (Bernstein and Yang, "Fast constant-time gcd
    computation and modular inversion"), as src/modinv64_impl.h uses them, on integers.

    A state is (e, f, g) with f odd. [edivstep] uses eta = - delta, where delta is the counter
    of the paper (which starts at 1); it is used by secp256k1_modinv64_divsteps_62_var. *)
From Coq Require Import ZArith.
Local Open Scope Z_scope.

Definition dstate : Type := Z * Z * Z.

Definition dst_e (s : dstate) : Z := fst (fst s).
Definition dst_f (s : dstate) : Z := snd (fst s).
Definition dst_g (s : dstate) : Z := snd s.

Definition edivstep (s : dstate) : dstate :=
  let '(eta, f, g) := s in
  if andb (eta <? 0) (Z.odd g) then (- eta - 1, g, (g - f) / 2)
  else (eta - 1, f, (g + (g mod 2) * f) / 2).

Definition edivsteps (n : nat) (s : dstate) : dstate := Nat.iter n edivstep s.
