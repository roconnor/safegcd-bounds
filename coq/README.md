# Coq proof of bounds on divsteps iterations in safegcd

This directory contains Coq proofs that establish upper bounds on the number of iterations needed for divsteps and hddivsteps.
The `divsteps` directory contains a generic proof that `⌈(11585⋅b + 1) / 4096⌉` iterations is sufficient for `b`-bit inputs.
The `slowdivsteps` directory preserves the older, sharper computation that 724 iterations of `divsteps.step` suffice for 256-bit inputs.
The `hddivsteps` directory contains a generic proof that `⌈(9437⋅b + 1) / 4096⌉` iterations is sufficient for `b`-bit inputs.

## Building

The proof has been developed using [Coq 8.13](https://coq.inria.fr/news/coq-8-13-0-is-out.html) and this is a requirement (although the proof could be backported to work with earlier versions of Coq).

To build the generic `divsteps` or `hddivsteps` proof, run the following commands in its directory. The preserved `slowdivsteps` development is excluded because its pre-existing Coq 8.13.2 `export` attribute failure was reproduced on base.

```
$ coq_makefile -f _CoqProject -o Makefile

$ make -j2
```

## Results

The main theorems of this development are in `divsteps/divsteps_power.v`, `slowdivsteps/divsteps724_proof.v`, and `hddivsteps/hddivsteps_power.v`.
Two applications of the `divsteps` result are given in `divsteps/divsteps725.v` and `divsteps/divsteps1474.v`, which establish 725-step and 1474-step bounds for 256-bit and 521-bit inputs.
Two applications of the `hddivsteps` result are given in `hddivsteps/hddivsteps590.v` and `hddivsteps/hddivsteps1201.v` which establish a 590 step bound for 256 bit inputs and a 1201 step bound for 521 bit inputs.
During the build these files will each print the main theorems and then print any assumptions that these theorems depend on.
For example, when building the `hddivsteps` project, the following output should be printed:

```
hddivsteps_gcd_bits
     : forall (f g : Z) (b n : nat),
       Z.Odd f ->
       (0 <= g <= f)%Z ->
       (f <= 2 ^ Z.of_nat b)%Z ->
       (Z.to_nat 9437 * b + 1 <= 4096 * n)%nat ->
       let st := Nat.iter n hddivsteps.step (hddivsteps.init f g) in
       hddivsteps.g st = 0%Z /\ Z.abs (hddivsteps.f st) = Z.gcd f g
Closed under the global context
```

Similar theorems will also be printed for the applications in `hddivsteps/hddivsteps590.v` and `hddivsteps/hddivsteps1201.v`.

The `divsteps` theorem has the same shape, with the arithmetic premise `Z.to_nat 11585 * b + 1 <= 4096 * n` and iteration function `divsteps.step`.

The main `hddivsteps` theorem concludes under the conditions that `f` is odd, bounded by `2^b` and `0 <= g <= f` and if `n` is such that `9437 * b + 1 <= 4096 * n`, that the `hddivsteps.g` field of the state after  iterating `hddivsteps.step` n times from the `hddivsteps.init f g` state is 0 and the absolute value of the `hddivsteps.f` field is the GCD of `f` and `g`.

The formal definitions of `hddivsteps.State`, `hddivsteps.step` function, and the initial `hddivsteps.init` state can be found at the top of the `hddivsteps/hddivsteps_def.v` file:

```
Definition INC : Z := 2.

Module hddivsteps.

Record State : Set :=
 { delta : Z
 ; f : Z
 ; g : Z
 ; d : Z
 ; e : Z
 ; modulus : Z
 }.

Definition init f g := 
{| delta := 1
 ; f := f
 ; g := g
 ; d := 0
 ; e := 1
 ; modulus := f
 |}.

Section Step.

Let div2M (M x : Z) : Z :=
 (if Z.odd x then x + M else x) / 2.

Definition step (st : State) : State :=
if Z.even (g st)
  then {| delta := INC + delta st
        ; f := f st
        ; g := g st / 2
        ; d := d st
        ; e := div2M (modulus st) (e st)
        ; modulus := modulus st
        |}
  else if (0 <? delta st)%Z
         then {| delta := INC - delta st
               ; f := g st
               ; g := (g st - f st) / 2
               ; d := e st
               ; e := div2M (modulus st) (e st - d st)
               ; modulus := modulus st
               |}
         else {| delta := INC + delta st
               ; f := f st
               ; g := (g st + f st) / 2
               ; d := d st
               ; e := div2M (modulus st) (e st + d st)
               ; modulus := modulus st
               |}.

(* ... *)

End Step.
End hddivsteps.
```

The `Closed under the global context` statements mean that Coq has verified these theorems to hold without the use of any assumptions.

Similar output is produced when building the `divsteps` project.
