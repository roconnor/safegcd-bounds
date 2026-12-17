# Coq proof of bounds on iterations for safegcd

This directory contains Coq proofs that establish upper bounds on the number of iterations needed for the safegcd algorithm.
The `divsteps` directory contains a proof that `⌈(11585⋅b + 1) / 4096⌉` iterations suffice for `b`-bit inputs for the original "δ₀ = 1" safegcd algorithm.
The `hddivsteps` directory contains a proof that `⌈(9437⋅b + 1) / 4096⌉` iterations suffice for `b`-bit inputs for the modified "δ₀ = ½" safegcd algorithm.
The `slowdivsteps` directory contains a legacy, specialized, but slightly sharper, proof that 724 iterations suffice for 256-bit inputs for the original "δ₀ = 1" safegcd algorithm.

## Building

The proofs have been developed using [Coq 8.13](https://coq.inria.fr/news/coq-8-13-0-is-out.html) and this is a requirement (although the proofs could be backported to work with earlier versions of Coq).

To build the generic `divsteps`, `hddivsteps`, or `slowdivsteps` projects, run the following commands from the corresponding project directory.

```sh
coq_makefile -f _CoqProject -o Makefile
make -j2
```

**Note:** The `slowdivsteps` project can take multiple days to verify.

## Results

The main generic theorems are in:

- `divsteps/divsteps_power.v`
- `hddivsteps/hddivsteps_power.v`

Applications of these theorems to specific input sizes are provided in the following files:

- `divsteps/divsteps725.v` establishes a 725-iteration bound for 256-bit inputs.
- `divsteps/divsteps1474.v` establishes a 1474-iteration bound for 521-bit inputs.
- `hddivsteps/hddivsteps590.v` establishes a 590-iteration bound for 256-bit inputs.
- `hddivsteps/hddivsteps1201.v` establishes a 1201-iteration bound for 521-bit inputs.

The main result for the specialized `slowdivsteps` project is in `slowdivsteps/divsteps724.v`, which establishes a 724-iteration bound for 256-bit inputs.

During the build, these files will each print the main theorems, followed by any assumptions that these theorems depend on.
For example, when building the `hddivsteps` project, the following output should be printed:

```text
hddivsteps_gcd_bits
     : forall (b : Z) (n : N),
       (9437 * b + 1 <= 4096 * Z.of_N n)%Z ->
       forall f g : Z,
       Z.Odd f ->
       (f <= 2 ^ b)%Z ->
       (0 <= g <= f)%Z ->
       let st := N.iter n hddivsteps.step (hddivsteps.init f g) in
       Znumtheory.Zis_gcd f g (hddivsteps.f st) /\ hddivsteps.g st = 0%Z
Closed under the global context
```

Similar theorems will also be printed for the applications in `hddivsteps/hddivsteps590.v` and `hddivsteps/hddivsteps1201.v`.

The main `hddivsteps` theorem first takes a bit bound *b*, an iteration count *n*, and the premise 9437⋅*b* + 1 ≤ 4096⋅*n*. It then takes integers *f* and *g* under the following conditions:

- *f* is odd,
- *f* is bounded by 2<sup>*b*</sup>,
- *g* is nonnegative and no greater than *f*,

then after iterating `hddivsteps.step` *n* times from the `hddivsteps.init f g` state the resulting state `st` satisfies:

- `Znumtheory.Zis_gcd f g (hddivsteps.f st)` holds, giving the signed gcd relation.
- `hddivsteps.g st` = 0.

The formal definitions of `hddivsteps.State`, the `hddivsteps.step` function, and the initial `hddivsteps.init` state can be found at the top of the `hddivsteps/hddivsteps_def.v` file:

```coq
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

The `Closed under the global context` statements mean that Coq has verified that these theorems do not depend on any additional assumptions.

Similar output is produced when building the `divsteps` project, but with the premise `11585 * b + 1 <= 4096 * n` and using the `divsteps` iteration function.
