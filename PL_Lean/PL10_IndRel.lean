set_option autoImplicit false

/-
# Inductively defined relations

In this lab we study **inference rules** in Lean, and we experiment with the
associated proof technique, **rule induction**.

As a use case throughout this lab lecture we will use a simple language of boolean
expressions, proving properties about its semantics.

The key observation is a new row in the Curry–Howard dictionary of the previous labs:

    an inference rule is a type constructor,
    and a derivation is a term built from constructors.

By the end of the lab, you should be able to:

* translate a system of inference rules into an `inductive` definition in `Prop`;
* build derivations, in term mode and in tactic mode;
* use `cases` to prove an **inversion** result;
* use `induction` to prove a result by **rule induction**;
* formalize in Lean a language of boolean expressions: its small-step and big-step semantics,
  determinism, the multi-step relation `--->*`, and the equivalence between the two semantics.

You find additional extended exercises in the file `PL10_IndRelEx.lean`.
-/


section Even_numbers

/-
## Inference rules and derivations

We begin with a very small example, which allows us to isolate the new ideas: the set of
even numbers. Instead of defining "even" as a function (as we did in previous lecturesa),
we define it by two inference rules:

                                  Even n
    ---------- [Ev-Zero]        ---------------- [Ev-Add2]
      Even 0                      Even (n + 2)

* The rule `Ev-Zero` has no premises (it is an *axiom*): `0` is even.
* The rule `Ev-Add2` has one premise: if `n` is even, then `n + 2` is even.

The set of even numbers is the **smallest** set closed under the two rules:
a number `n` is even if and only if there is a finite *derivation* that ends with `Even n`.

In Lean, a system of rules is an `inductive` definition, with one constructor for each rule.
The result type of a constructor is the *conclusion* of the rule, and its arguments
are the *premises* (and the variables, such as `n`, that occur in the rule).

Since we are interested in *propositions* (statements that are derivable or not),
and not in data, the definition lives in `Prop`.
-/

inductive Even : Nat → Prop where
  | zero : Even 0
  | add_two (n : Nat) : Even n → Even (n + 2)

#check Even.zero        -- an axiom
#check Even.add_two     -- an inference rule
#check Even.add_two 4   -- an instance of the inference rule


/-
Compare with the inductive types of the previous labs, such as `Nat` and `List`:

* an inductive **type** (in `Type`) defines *data*: its constructors build values;
* an inductive **predicate** or **relation** (in `Prop`) defines a *proposition* that
  depends on its arguments: its constructors are *rules*, and a term of type `Even 4`
  is a proof (called *derivation*) of `Even 4`.

A derivation is a tree of rule instances. For example:

                --------------- [Ev-Zero]
                     Even 0
                --------------- [Ev-Add2], n = 0
                     Even 2
                --------------- [Ev-Add2], n = 2
                     Even 4

In Lean, we can write a derivation as a term, by applying the constructors.
-/

theorem even_four : Even 4 :=
  Even.add_two 2 (Even.add_two 0 Even.zero)

/-
In **tactic mode** we build  a derivation *backwards* (from the conclusion to the axioms),
Using `apply` with a rule replaces the goal with the premises of the rule.
-/

theorem even_four_tac : Even 4 := by
  apply Even.add_two 2        -- goal: Even 2
  apply Even.add_two 0        -- goal: Even 0
  exact Even.zero


/-
__Exercise (difficulty: 1/4)__ Derive `Even 6`, first in term mode and then in tactic mode.
-/

theorem even_six : Even 6 :=
  sorry

theorem even_six_tac : Even 6 := by
  sorry


/-
Is there a derivation of `Even 3`? Look at the two rules, and try to build a derivation
from the conclusion: what could the last rule be?
-/

-- example : Even 3 := by
--   apply Even.add_two 1
--   sorry    -- what could we write here?

/-
There is **no** derivation of `Even 3`. Indeed:
- The last rule of a derivation of `Even 3` cannot be `Ev-Zero`, whose conclusion is `Even 0`;
- So, it must be `Ev-Add2` with `n + 2 = 3`, i.e. `n = 1`, and the premise would be `Even 1`.
  Therefore, in order for `Even 3` to be derivable, we must derive `Even 1`. We have that:
  - The last rule of a derivation of `Even 1` cannot be `Ev-Zero`, since `1 ≠ 0`
  - It cannot be `Ev-Add2`, since `1` is not of the form `n + 2`.

So `Even 1` is not derivable, and consequently `Even 3` is not derivable.

This kind of reasoning ("look at the possible last rules") is called **inversion**.
It is valid because the set is the *smallest* closed under the rules: nothing is derivable
unless a rule produces it.
-/

end Even_numbers



section Inversion

/-
## Inversion: `cases` on a derivation

Suppose that we have a derivation `h : Even 1`. To use it, we ask: which rule could
have produced it?

This is what `cases h` does: for every constructor of `Even`, Lean checks whether
the conclusion of the rule can match the number `1`. Then:
* the constructors that cannot are discarded;
* for each of the others we get a case, with the premises of the rule as hypotheses.

For `Even 1` no constructor matches, so there are no cases left, and the goal is solved:
from an impossible derivation, anything follows.
-/

theorem not_even_one : ¬ Even 1 := by
  intro h          -- h : Even 1 ⊢ False
  cases h          -- no rule can conclude `Even 1`: no goals are left

/-
For `Even 3`, the constructor `zero` is discarded (`0 ≠ 3`), but `add_two` is possible,
with `n + 2 = 3`: Lean solves the equation and gives us `n = 1` and the premise `Even 1`.
We close the case using the previous theorem.
-/

theorem not_even_three : ¬ Even 3 := by
  intro h          -- h : Even 3 ⊢ False
  cases h with
  | add_two n h' =>
    -- Lean has discovered that n = 1, so h' : Even 1
    apply not_even_one h'


/-
In the previous example, we have used inversion on a specific number.

In general, inversion can be used on terms. In the following theorem, the index is `n + 2`:
the rule `zero` is discarded (`0` is not of the form `n + 2`), so only `add_two` remains,
and its premise tells us that `n` is even.  This is the "converse" of the rule `Ev-Add2`.
-/

theorem even_inv {n : Nat} (h : Even (n + 2)) : Even n := by
  cases h with
  | add_two m h' =>
    exact h'

/-
First, note that only one case is produced: `add_two`. The case `zero` is impossible,
because its conclusion `Even 0` does not match `Even (n + 2)`, for any `n`.

Then, note what `cases` did not do: it did not tell us anything about *all* even numbers.
It looked at the *last* rule of one derivation. To reason about all the rules *at once*,
including the premises of the rules, we need induction.
-/

/-
__Exercise (difficulty: 1/4)__ Prove that `5` is not even.
-/

theorem not_even_five : ¬ Even 5 := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Prove that `n + 2` is even if and only if `n` is even.
-/

theorem even_iff_add_two {n : Nat} : Even (n + 2) ↔ Even n := by
  sorry

end Inversion



section Rule_induction

/-
## Rule induction

Inversion looks at the last rule only. To prove a property

    `P n` for **every** `n` such that `Even n`

we use **rule induction**. Since the set defined by rules is the smallest one
closed under the rules, it is enough to show that the property is closed under the rules:

  to prove
      ∀ n, Even n → P n

  it suffices to prove
      [Ev-Zero]:   P 0
      [Ev-Add2]:   ∀ n, Even n → P n → P (n + 2)       (P n is the induction hypothesis)

Note that there is one case for each rule; the cases for the rules with premises
that belong to the set have an induction hypothesis for each such premise.

We can state the principle as a theorem, whose proof is a single `induction`.
-/

theorem even_ind (P : Nat → Prop)
    (h0 : P 0)
    (h2 : ∀ n, Even n → P n → P (n + 2)) :
    ∀ n, Even n → P n := by
  intro n h
  induction h with
  | zero => exact h0
  | add_two k hk ih => exact h2 k hk ih

/-
Look at the second case: `hk : Even k` is the premise of the rule, and `ih : P k` is the
**induction hypothesis**, which says that the property holds for the premise. The goal is
`P (k + 2)`, the property for the conclusion.
-/

/-
__Exercise (difficulty: 2/4)__ Use rule induction to prove that every even number
is the sum of a number with itself.
-/

theorem even_double {n : Nat} (h : Even n) : ∃ k, n = k + k := by
  sorry


/-
Note that we could not have proved `even_double` with `cases h` instead of `induction h`.

Indeed, with `cases h`, the second case would give us `m` and `hm : Even m`,
but no information about `m`: there would be no `ih`, and we would have to prove
`∃ k, m + 2 = k + k` for an arbitrary even `m`, which is the original problem again.
-/


/-
__Exercise (difficulty: 2/4)__ Prove that an even number is never followed by an even
number: if `n` is even then `n + 1` is not.

Hint: by rule induction on the derivation of `Even n`. The case `zero` is `not_even_one`.
In the inductive case, first use the induction hypothesis, then apply rule inversion with `even_inv`.
-/

theorem even_not_succ {n : Nat} (h : Even n) : ¬ Even (n + 1) := by
  sorry


/-
__Exercise (difficulty: 2/4)__ Prove that the sum of two even numbers is even.

Hint: rule induction on the derivation of `Even n` (the first one).
-/

theorem even_add {n m : Nat} (hn : Even n) (hm : Even m) : Even (n + m) := by
  sorry


/-
## Generalizing the induction hypothesis

Let us prove the converse of `even_double`: a number that is the sum of another number
with itself is even.  Here the derivation of `Even n` does not exist yet: we must build
it, and the induction is on the number `k`, not on a derivation.

    theorem double_even {n : Nat} (h : ∃ k, n = k + k) : Even n := by

After `rcases h with ⟨k, hk⟩`, the proof state is

    n k : Nat
    hk : n = k + k
    ⊢ Even n

The natural idea is to do induction on `k`. But there is a trap: what exactly is the statement
that we prove by induction? The tactic `induction k` proves a statement `P k` for all `k`,
where `P k` is the current goal seen as a function of `k`.

Now, the goal `Even n` does not mention `k`, but the hypothesis `hk` does, so Lean moves `hk`
as an antecedent into the statement. The variable `n` is not touched: it is one fixed number.

    P k   =   (n = k + k → Even n)          -- here `n` is fixed

In the case `succ j`, the induction hypothesis `ih` is `P j`, that is `ih : n = j + j → Even n`.
To use it we would have to prove `n = j + j`, but `hk` now says that `n = (j + 1) + (j + 1)`.
The premise of `ih` is therefore false, and `ih` is useless.

The reason is that the step needs to know that the *smaller* number `j + j` is even,
while `ih` speaks about `n` itself.

To be useful, the induction hypothesis of the case `succ j` should have the following form:

    ih : ∀ n, n = j + j → Even n

In this way, we could prove `Even n` as follows:

    1. We know from `hk` that `n = (j + 1) + (j + 1)`, that is, `n = j + j + 2`;
    2. We use `Even.add_two` to reduce the goal `Even (j + j + 2)` to `Even (j + j)`
    3. We then apply the induction hypothesis to the number `j + j`
    4. It remains to prove `j + j = j + j`, which is true by reflexivity.

In Lean this is done through `induction k generalizing n`.

There is another way to obtain the same effect: `subst hk` replaces `n` with `k + k` everywhere.
The goal `Even (k + k)` then mentions only `k`, and the induction hypothesis is simply `Even (j + j)`.
In both ways, the statement proved by induction has no fixed variable that should actually change.
-/

/-
__Exercise (difficulty: 3/4)__ Prove that a number that is the sum of another number with itself is even.

Hint: `rcases` the hypothesis with `⟨k, hk⟩`, then `induction k generalizing n`
-/
theorem double_even {n : Nat} (h : ∃ k, n = k + k) : Even n := by
  sorry

end Rule_induction



section Boolean_language

/-
## The language of boolean expressions

Now we formalize a simple language of boolean expressions:

    t ::= true | false | if t then t else t                (terms)
    v ::= true | false                                     (values)

The set of terms is defined by an **inductive type** (it is data: `Term : Type`).
-/

inductive Term : Type where
  | tru : Term
  | fls : Term
  | ite : Term → Term → Term → Term


/-
We define three terms to use in examples. Here, `abbrev` is a `def` that Lean unfolds
automatically, which makes the examples below easier to type check.
-/

abbrev exS : Term := Term.ite Term.tru Term.fls Term.fls    -- s = if true then false else false
abbrev exT : Term := Term.ite exS Term.tru Term.tru         -- t = if s then true else true
abbrev exU : Term := Term.ite Term.fls Term.tru Term.tru    -- u = if false then true else true


/-
### Values

We define values as **a predicate** on terms. This is an inductive definition given
by two axioms:

    -------------- [V-True]        -------------- [V-False]
      Value true                     Value false
-/

inductive Value : Term → Prop where
  | tru : Value Term.tru
  | fls : Value Term.fls


/-
The small-step semantics is a **relation** on terms:

    ------------------------------------  [E-IfTrue]
      if true then t1 else t2 ---> t1

    ------------------------------------  [E-IfFalse]
      if false then t1 else t2 ---> t2

                    t0 ---> t0'
    -----------------------------------------------------  [E-If]
      if t0 then t1 else t2 ---> if t0' then t1 else t2

We define the semantics in Lean as an inductive relation `Step : Term → Term → Prop`.
The first `Term` argument represents the term before the transition, and
the second that after the transition.

The variables of the rules are implicit arguments of the constructors: Lean infers them
by unification, so that a derivation is written with the rule names only.
-/

inductive Step : Term → Term → Prop where
  | E_IfTrue  {t1 t2 : Term} :
      Step (Term.ite Term.tru t1 t2) t1
  | E_IfFalse {t1 t2 : Term} :
      Step (Term.ite Term.fls t1 t2) t2
  | E_If {t0 t0' t1 t2 : Term} :
      Step t0 t0' →
      Step (Term.ite t0 t1 t2) (Term.ite t0' t1 t2)

/-
Using our example terms, we prove that `t ---> u`. Recall its derivation tree:

      ------------------------------------------------  [E-IfTrue]
        s = if true then false else false ---> false
      ----------------------------------------------------------------------  [E-If]
        t = if s then true else true ---> if false then true else true = u
-/

example : Step exT exU := by
  apply Step.E_If
  apply Step.E_IfTrue


/-
### Normal forms

A term is a **normal form** if there is no step from it.
-/

def NormalForm (t : Term) : Prop := ∀ t', ¬ Step t t'


/-
### Values are normal forms

The proof works as follows:
1. we assume that a value `t` makes a step to some `t'`;
2. by inversion, we look at the possible values `t`: `true` or `false`;
3. by `cases`, we find that no rule of `Step` has a conclusion that starts from them.
-/

theorem value_is_normal {t : Term} (hv : Value t) : NormalForm t := by
  unfold NormalForm
  intro t'
  intro hs
  cases hv with
  | tru => cases hs
  | fls => cases hs


/-
### Normal forms are values

We prove the converse of `value_is_normal`, i.e. `NormalForm t → Value t`.

1. Classical proof:
   - `not_normal_step_classical`: ¬NormalForm t → ∃ t', t ---> t'
   - `normal_is_value_classical`

2. Constructive proof:
   - `progress_bool`: Value t ∨ ∃ t', t ---> t'
   - `normal_is_value`
   - `not_normal_step`: constructive version of `not_normal_step_classical`.

3. Corollary:
   - `value_iff_normal`: Value t ↔ NormalForm t
-/

/-
If `t` is not in normal form, then `t` takes a step.

*Proof sketch*: By contradiction. Assume that there is no t' such that t ---> t'.
Then, for all t', ¬(t ---> t'): this means that t is in normal form,
contradicting the hypothesis.

Note that this proof uses classical logic (`Classical.byContradiction`).
In general, from ¬(∀ t', ¬ P t') we cannot constructively obtain ∃ t', P t':
knowing that "not every t' fails" does not tell us *which* t' works.
For our `Step` relation, a constructive proof exists, but it relies on
`progress_bool` (proved below), which computes the witness t'.
-/

theorem not_normal_step_classical {t : Term} : ¬NormalForm t → ∃ t', Step t t' := by
  intro hnf
  apply Classical.byContradiction
  intro nex
  apply hnf
  unfold NormalForm
  intro t'
  intro hs
  apply nex
  exact ⟨t', hs⟩


/-
If t is in normal form, then it is a value

*Proof sketch*: We prove the contrapositive: if t is not a value, then t is not a normal form.
By structural induction on t:
- true: false premise
- false: false premise
- if t0 then t1 else t2: we have the following subcases:
	- t0 = true: t takes a step with [E-IfTrue]
	- t0 = false: t takes a step with [E-IfFalse]
	- t0 not a value: by the IH t0 is not in normal form, so t0 ---> t0’. Then, t takes a step with [E-If]
-/

theorem normal_is_value_classical {t : Term} (hn : NormalForm t) : Value t := by
  have contrapositive_conv {P Q : Prop} : (¬Q → ¬P) → (P → Q) := by
    intro h p
    apply Classical.byContradiction
    intro nq
    exact h nq p
  have not_value_is_not_normal {t : Term} : ¬Value t → ¬NormalForm t := by
    intro nv
    intro hn
    induction t with
    | tru =>
      apply nv
      apply Value.tru
    | fls =>
      apply nv
      apply Value.fls
    | ite t0 t1 t2 ih0 =>
      cases t0 with
      | tru =>
        unfold NormalForm at hn
        have hs : Step (Term.tru.ite t1 t2) t1 := Step.E_IfTrue
        apply hn t1
        exact hs
      | fls =>
        unfold NormalForm at hn
        have hs : Step (Term.fls.ite t1 t2) t2 := Step.E_IfFalse
        apply hn t2
        exact hs
      | ite t00 t01 t02 =>
        let t0 := t00.ite t01 t02
        have nv0 : ¬Value t0 := by
          intro hf
          unfold t0 at hf
          cases hf
        have nf0 : NormalForm t0 → False := by apply ih0 nv0
        have ex0 : exists t0', Step t0 t0' := by
          apply not_normal_step_classical nf0
        rcases ex0 with ⟨t0',h0'⟩
        unfold NormalForm at hn
        apply hn (t0'.ite t1 t2)
        apply Step.E_If h0'
  -- back to the main theorem: NormalForm t → Value t
  apply contrapositive_conv not_value_is_not_normal
  exact hn

/-
The proofs above rely on classical logic. We prove below a stronger statement,
which admits a (much simpler) constructive proof:

    **progress**: for every term `t`, either `t` is a value, or it makes a step.

The proof is by **structural induction on the term** (`induction t`; one case for each
constructor of `Term`).

__Exercise (difficulty: 3/4)__ Prove progress.

Hint: the cases `tru` and `fls` are immediate. In the case `ite t0 t1 t2`, the goal
is to show that the term takes a step. We have an induction hypothesis for each subterm;
only `ih0`, about the guard, is needed. Then `rcases ih0` gives two subcases:
* if the guard is a value, use `E_IfTrue` or `E_IfFalse` to give the step;
* if the guard takes a step, use `E_If`.
-/

theorem progress_bool (t : Term) : Value t ∨ ∃ t', Step t t' := by
  sorry


/-
__Exercise (difficulty: 2/4)__ Use progress to prove that a normal form is a value.
Hint: apply progress to `t`.
-/

theorem normal_is_value {t : Term} (hn : NormalForm t) : Value t := by
  sorry


theorem not_normal_step {t : Term} : ¬NormalForm t → ∃ t', Step t t' := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Combine the previous results to prove that
*values and normal forms coincide*.

We note that the two notions coincide because of the particular language.
When we add numbers and arithmetic, a term such as `if 0 then true else false` will be
a *normal form* that is *not a value*: it is *stuck*.
Then, progress will hold only for well-typed terms.
-/

theorem value_iff_normal {t : Term} : Value t ↔ NormalForm t :=
  sorry


/-
### Determinism of the small-step relation

Determinism of `--->` means that: if `t ---> t'` and `t ---> t''`, then `t' = t''`.
The proof is by induction on the derivation of `t ---> t'`. Let us look at it again:

* `E-IfTrue`: `t = if true then t1 else t2 ---> t1 = t'`.  Since no other rule applies
  to `t` (comment: this is an inversion), `t'' = t1 = t'`.
* `E-IfFalse`: similar.
* `E-If`: `t = if t0 then t1 else t2 ---> if t0' then t1 else t2 = t'`, with `t0 ---> t0'`.
  The second derivation also ends with `E-If`, with `t0 ---> t0''`.  By the induction
  hypothesis, `t0' = t0''`; hence `t' = t''`.
-/

/-
__Exercise (difficulty: 3/4)__ Prove that the relation ---> is deterministic.

Hint: A detail is important: the induction hypothesis must say "for **every** second derivation".
So we write the theorem in the form

    Step t t' → ∀ t'', Step t t'' → t' = t''

and we do the induction on the *first* derivation, with the quantifier `∀ t''` still in the goal.
If we introduced the second derivation *before* the induction, the induction hypothesis would only
talk about that one fixed derivation, which in the case `E-If` is about a *different* term `t0`,
and it would be useless.  The two forms of the statement are logically equivalent.
-/

theorem step_deterministic {t t' : Term} (h' : Step t t') :
    ∀ t'', Step t t'' → t' = t'' := by
  sorry

end Boolean_language



section Reflexive_transitive_closure

/-
## Reflexive and transitive closure

Given a relation `R`, we define its **reflexive and transitive closure** `Star R a b`
by the following system of inference rules:

    ------------- [S-Refl]
      Star R a a

      R a b      Star R b c
    ------------------------- [S-Step]
      Star R a c

-/

inductive Star {A : Type} (R : A → A → Prop) : A → A → Prop where
  | refl {a : A} : Star R a a
  | step {a b c : A} : R a b → Star R b c → Star R a c


/-
The relation `Star` is *polymorphic*: `A` is the type of the elements, `R` is a relation on `A`,
and these are **parameters** of the definition (they are the same in both rules).

The two elements of `A` are called **indices**: they change from the premise to the conclusion
of `S-Step`. The `induction` tactic works with indices that are variables.
-/

/-
__Exercise (difficulty: 1/4)__ Prove the following result. When `R` is a single-step transition
relation, it says that a single step is also a multi-step reduction.
-/

theorem Star.single {A : Type} {R : A → A → Prop} {a b : A} (h : R a b) :
    Star R a b := by
  sorry

/-
__Exercise (difficulty: 2/4)__ Prove the following result. When `R` is a single-step transition
relation, it says that reductions can be concatenated.

Hint: By induction on the first derivation; the second one is kept in the goal (as `Star R b c → ...`),
to have an induction hypothesis that is general enough, as in the proof of determinism.
-/

theorem Star.trans {A : Type} {R : A → A → Prop} {a b c : A}
    (h1 : Star R a b) : Star R b c → Star R a c := by
  sorry

end Reflexive_transitive_closure



section Multi_step_reduction

/-
## Multi-step reduction

The relation `t --->* t'` of the language of boolean expressions means:

  `t` reduces to `t'` in zero or more steps

We can formalize it as the reflexive and transitive closure of `--->`, i.e. `Star Step t t'`.

Here is the reduction of `if t then false else false` (where `t` is `exT`):

    if t then false else false
    ---> if u then false else false      by E-If (E-If E-IfTrue)    (t ---> u)
    ---> if true then false else false   by E-If E-IfFalse          (u ---> true)
    ---> false                           by E-IfTrue

In Lean, each step is a derivation of `Step`, and the whole evaluation is a chain of
applications of `Star.step`, ending with `Star.refl`. This is not easy to read:
-/

example : Star Step (Term.ite exT Term.fls Term.fls) Term.fls :=
  Star.step (Step.E_If (Step.E_If Step.E_IfTrue))
    (Star.step (Step.E_If Step.E_IfFalse)
      (Star.step Step.E_IfTrue Star.refl))

/-
In tactic mode the same evaluation can be built step by step with `refine`.
Each `refine Star.step (...) ?_` gives one step and leaves the rest of the evaluation
as the new goal.

The tactic `refine e ?_` e behaves like `exact e`, except that unnamed (`?_`) holes in `e`
that are not solved by unification with the main goal's target type are converted into new goals.
-/

example : Star Step (Term.ite exT Term.fls Term.fls) Term.fls := by
  refine Star.step (Step.E_If (Step.E_If Step.E_IfTrue)) ?_
  refine Star.step (Step.E_If Step.E_IfFalse) ?_
  refine Star.step Step.E_IfTrue ?_
  exact Star.refl


/-
__Exercise (difficulty: 1/4)__ Derive the evaluation `Star Step (if u then false else true) false`,
where `u = if false then true else true` is `exU`.

Hint: two steps; the first is inside the guard.
-/

example : Star Step (Term.ite exU Term.fls Term.tru) Term.fls := by
  sorry


/-
__Exercise (difficulty: 2/4)__ The rule `E-If` says that a step of the guard gives a step of
the whole conditional. We establish a similar results for multi-step reductions:
if `t0 --->* t0'` then `if t0 then t1 else t2 --->* if t0' then t1 else t2`.

Hine: By induction on the derivation of `Star Step t0 t0'`. In the case `step`, the rule `E_If`
turns the step of the guard into a step of the conditional, and `ih` is the rest of the evaluation.
-/

theorem star_ite_cond {t0 t0' : Term} (t1 t2 : Term) (h : Star Step t0 t0') :
    Star Step (Term.ite t0 t1 t2) (Term.ite t0' t1 t2) := by
  sorry

end Multi_step_reduction


section Normalization

/-
## Normalization

We prove that every term evaluates in zero or more steps to a normal form.

The proof will be by induction on the `size` of the term:
-/

def size : Term → Nat
  | Term.tru => 1
  | Term.fls => 1
  | Term.ite t0 t1 t2 => size t0 + size t1 + size t2 + 1

example : size (Term.ite Term.tru Term.fls Term.fls) = 4 := by rfl


/-
__Exercise (difficulty: 2/4)__ Each step strictly decreases the size of the term.

Hint: by induction on the derivation of t ---> t'.
- [E-IfTrue]  size(t1) < size(if true then t1 else t2)
- [E-IfFalse] size(t2) < size(if false then t1 else t2)
- [E-If]      by the IH, size(t0') < size(t0), and the sizes of t1 and t2 are unchanged.
-/

theorem step_size {t t' : Term} (h : Step t t') : size t' < size t := by
  sorry


/-
__Exercise (difficulty: 3/4)__ For each `n`, if a `size t` is less than `n`, then
`t` reduces to some normal form.

Hint: By induction on `n`:
- n = 0: no term has size < 0.
- n + 1: by `progress_bool`, either t is a value or t ---> t' for some t'.
  - If t is a value, then it is a normal form (`value_is_normal`), and t --->* t.
  - If t ---> t', then size(t') < size(t) ≤ n by `step_size`.  By the IH,
    t' --->* t'' for some normal form t''.  Then t ---> t' --->* t''.
-/

theorem normalization_aux (n : Nat) :
    ∀ t, size t < n → ∃ t', NormalForm t' ∧ Star Step t t' := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Every term evaluates in zero or more steps to a normal form.
-/

theorem normalization (t : Term) : ∃ t', NormalForm t' ∧ Star Step t t' := by
  sorry

end Normalization
