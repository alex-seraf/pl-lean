set_option autoImplicit false

/-
# Specify, implement, verify: a student database

In this lab we develop a student database in three phases:

1. **Specification.** State what every correct implementation must guarantee.
2. **Implementation.** Implement the operations on a list of student records.
3. **Verification.** Prove that the implementation satisfies the specification.

A fourth phase shows why specifications matter: we write *wrong* implementations
and use the specification to detect them.

A specification describes *what* an operation must do, without committing to *how* it is
implemented.  The proofs in the verification phase connect the executable code with its
requirements.

By the end of the exercise, you should be able to:

* translate informal requirements into predicates and quantified propositions;
* distinguish state invariants from specifications of operations;
* recognize when a specification is too weak, because a wrong program satisfies it;
* implement recursive operations on lists;
* prove properties of the operations using case analysis and induction;
* package operations into an interface and proofs into a contract.
-/

/-
## Which tactics we use

All the proofs of this lab use tactics that you already know:

    intro    exact    apply       have          rfl       rw    (also `rw [...] at h`)
    cases    rcases   induction   constructor   unfold    simp  (also, `simp [...] at h`)

In some proofs, we give the hint to use a new tactic:

    by_cases h : p

This tactic divides the proof into two cases:

* in the first case, Lean adds the hypothesis `h : p`;
* in the second case, Lean adds the hypothesis `h : ¬ p`.

It formalizes the familiar reasoning: “either `p` holds, or it does not”.
For an arbitrary proposition, this corresponds to:

    rcases Classical.em p with h | h

However, if `p` is *decidable*, no classical reasoning is needed. For example,
equality between natural numbers is decidable.

This tactic is particularly useful when a definition contains a conditional.
For instance:

    by_cases h : s.grade ≥ 18

produces one case where `s.grade ≥ 18` and another where `¬s.grade ≥ 18`.
In each case, `simp [h]` can select and simplify the appropriate branch of:

    if s.grade ≥ 18 then ... else ...
-/

section Data_model_and_interface

/-
## Data model

A `Student` record contains an id, a name, a grade, and a Boolean indicating whether
the grade was awarded *cum laude*. A database is a list of records.
-/

structure Student where
  id    : Nat
  name  : String
  grade : Nat
  laude : Bool
  deriving Repr, DecidableEq

abbrev StudentDB := List Student

def sampleDB : StudentDB :=
  [ { id := 1, name := "Alice", grade := 28, laude := false },
    { id := 2, name := "Bruno", grade := 17, laude := false },
    { id := 3, name := "Clara", grade := 30, laude := true } ]


/-
## The interface

Before implementing the database, we declare the operations that an implementation must
provide. This structure gives only their names and types; it contains no implementation.
The operations are:

* `passed s`: has the student `s` passed the exam?
* `emptyDB`: the empty database;
* `addStudent s db`: add the record `s` to `db`;
* `findStudent id db`: look for a record with identifier `id`;
* `removeStudent id db`: remove all the records with identifier `id`;
* `hasPassed id db`: has the student with identifier `id` passed the exam?
* `countPassed db`: how many students in `db` have passed the exam?
-/

structure StudentDBOps where
  passed        : Student → Bool
  emptyDB       : StudentDB
  addStudent    : Student → StudentDB → StudentDB
  findStudent   : Nat → StudentDB → Option Student
  removeStudent : Nat → StudentDB → StudentDB
  hasPassed     : Nat → StudentDB → Bool
  countPassed   : StudentDB → Nat

end Data_model_and_interface



section Specification

/-
# Phase 1: specification

We divide the requirements into three groups:

* **state invariants** describe well-formed database states;
* **function specifications** describe the results of individual operations;
* **transition invariants** state that operations preserve the state invariants.

At this point we do not know how the operations are implemented. Therefore, each
specification is a proposition that is parameterized by the operations that it talks about.
For example, a specification of searching after adding takes as parameters a search
operation `find` and an addition operation `add`; it holds or not *for those operations*.

The contract at the end of this phase instantiates every specification with the
operations of an arbitrary `ops : StudentDBOps`.
-/

/-
## State invariants
-/


/-
A record is valid when its grade is at most 30, and a grade can be marked *cum laude*
only when it is 30.

This is not, technically, a state invariant, but it is a helper predicate that we use to
define the state invariant `ValidGrades`.
-/

def ValidStudent (s : Student) : Prop :=
  s.grade<=30 ∧ (s.laude = true → s.grade=30)


/-
A database has valid grades when every record occurring in it is valid.

Hint: use a bounded universal quantifier, `∀ s ∈ db, ...`.
Recall that `∈` checks membership: for example, the proposition `2 ∈ [1,2,3]` is provable.
Since list membership is decidable, Lean can also compute `decide (2 ∈ [1, 2, 3])`.
-/

def ValidGrades (db : StudentDB) : Prop :=
  ∀s ∈ db, ValidStudent s


/-
Identifiers are unique when any two records in the database with the same identifier are
actually the same record.

Hint: similar to the definition of injectivity.
-/

def UniqueIds (db : StudentDB) : Prop :=
  ∀s1 s2 : Student, s1 ∈ db ∧ s2 ∈ db → s1.id = s2.id → s1 = s2


/-
__Checkpoint__ Consider the following databases. Check which of them satisfy
`ValidGrades` and which satisfy `UniqueIds`. What about the empty database?
-/

def dbTooHigh : StudentDB :=
  [ { id := 1, name := "Dora", grade := 31, laude := false } ]

def dbBadLaude : StudentDB :=
  [ { id := 1, name := "Elia", grade := 25, laude := true } ]

def dbDuplicate : StudentDB :=
  [ { id := 1, name := "Fabio", grade := 20, laude := false },
    { id := 1, name := "Fabia", grade := 24, laude := false } ]



/-
## Function specifications
-/

/- A student has passed exactly when their grade is at least 18. -/

def PassedSpec (isPassed : Student → Bool) : Prop :=
  ∀s : Student, isPassed s = true ↔ s.grade>=18


/- Searching the empty database always returns `none`. -/

def FindEmptySpec (find : Nat → StudentDB → Option Student) (empty : StudentDB) : Prop :=
  ∀id : Nat, find id empty = none


/-
Immediately after adding `s`, searching for `s.id` returns `s`. This also specifies what
happens when an older record has the same identifier: the new record takes precedence.
-/

def FindAddSpec
    (find : Nat → StudentDB → Option Student)
    (add : Student → StudentDB → StudentDB) : Prop :=
  ∀s : Student, ∀db : StudentDB, find s.id (add s db) = some s


/- Adding a student `s` does not affect searches for students with a different identifier. -/

def FindAddOtherSpec
    (find : Nat → StudentDB → Option Student)
    (add : Student → StudentDB → StudentDB) : Prop :=
  ∀s : Student, ∀id : Nat, ∀db : StudentDB, s.id ≠ id → find id db = find id (add s db)

/-
__Checkpoint__ Does the specification guarantee the following property?

    If `s` occurs in `db`, searching for `s.id` returns `s`.

  Note that your answer must rely only on the specification, since no implementation
  has been given yet. So, you should think of an implementation that respects the
  specification but violates the property.
-/


/-
After removing an identifier, searching for it returns `none`.

Hint: keep this spec in mind when implementing `removeStudent`.
-/

def FindRemoveSpec
    (find : Nat → StudentDB → Option Student)
    (remove : Nat → StudentDB → StudentDB) : Prop :=
  ∀s : Student, ∀db : StudentDB, find s.id (remove s.id db) = none


/-
Removal must not create records.

Hint: if a record is present after `remove` is executed, then it was present before.

This spec will be useful when proving that removal preserves state invariants.
-/

def RemoveSubsetSpec (remove : Nat → StudentDB → StudentDB) : Prop :=
  ∀s : Student, ∀id : Nat, ∀db : StudentDB, s ∈ (remove id db) → s ∈ db


/-
__Checkpoint__  Is the specification of removal complete?  Consider the following
(wrong) implementation, which removes a student by throwing away the whole database:

    removeEverything id db = []

Which of `FindRemoveSpec`, `RemoveSubsetSpec` does it satisfy?
Think about the missing requirement before skipping to the next spec.
-/


/-
Removing the student with identifier `id` does not affect searches for a different identifier.

Hint: take inspiration from `FindAddOtherSpec`.
-/

def FindRemoveOtherSpec
    (find : Nat → StudentDB → Option Student)
    (remove : Nat → StudentDB → StudentDB) : Prop :=
  ∀id1 : Nat, ∀id2 : Nat, ∀db : StudentDB, id1 ≠ id2 → find id1 db = find id1 (remove id2 db)


/-
`hasPassed id db` returns true exactly when searching for `id` produces a student whose
record indicates a passing grade.

Hint: the right-hand side of the `↔` is an existential statement: there is a student `s`
such that the search returns `some s`, and the grade of `s` is at least 18.
-/

def HasPassedSpec
    (find : Nat → StudentDB → Option Student)
    (hasPassed : Nat → StudentDB → Bool)
    (passed : Student → Bool) : Prop :=
  ∀id : Nat, ∀db : StudentDB,
  hasPassed id db = true ↔ ∃s : Student, find id db = some s ∧ PassedSpec passed ∧ passed s


/-
`countPassed db` counts exactly the records accepted by `isPassed`.

Hint: `db.filter isPassed` is the list of the records of `db` that satisfy `isPassed`.
-/

def CountPassedSpec
    (isPassed : Student → Bool)
    (count : StudentDB → Nat) : Prop :=
  ∀db : StudentDB, count db = List.length (List.filter isPassed db)


/-
## Preservation of state invariants

Adding an arbitrary record cannot preserve all invariants: for example, a grade of 45
would destroy `ValidGrades`, and reusing an identifier would destroy `UniqueIds`.
The specifications must therefore state the necessary preconditions.
-/


/- The empty database satisfies `ValidGrades` -/

def EmptyValidGrades (empty : StudentDB) : Prop :=
  ValidGrades empty = true


/- Adding a record preserves `ValidGrades`. -/

def AddPreservesValidGrades (add : Student → StudentDB → StudentDB) : Prop :=
  ∀s : Student, ∀db : StudentDB,
  ValidStudent s = true → ValidGrades db = true → ValidGrades (add s db) = true


/- Removing a record preserves `ValidGrades`. -/

def RemovePreservesValidGrades (remove : Nat → StudentDB → StudentDB) : Prop :=
  ∀id : Nat, ∀db : StudentDB,
  ValidGrades db → ValidGrades (remove id db)


/- The empty database satisfies `UniqueIds` -/

def EmptyUniqueIds (empty : StudentDB) : Prop :=
  UniqueIds empty = true


/- Adding a record preserves `UniqueIds`. -/

def AddPreservesUniqueIds (add : Student → StudentDB → StudentDB) : Prop :=
  ∀s : Student, ∀db : StudentDB,
  UniqueIds db → (∀t ∈ db, s.id ≠ t.id) → UniqueIds (add s db)


/- Removing a record preserves `UniqueIds`. -/

def RemovePreservesUniqueIds (remove : Nat → StudentDB → StudentDB) : Prop :=
  ∀id : Nat, ∀db : StudentDB,
  UniqueIds db  → UniqueIds (remove id db)


/-
## The complete contract

This structure collects the obligations of a correct implementation.

Unlike `StudentDBOps`, whose fields are programs, its fields are propositions.
An element of `StudentDBContract ops` is therefore a package of correctness proofs.
-/

structure StudentDBContract (ops : StudentDBOps) : Prop where
  passed_correct              : PassedSpec ops.passed

  find_empty_correct          : FindEmptySpec ops.findStudent ops.emptyDB
  find_add_correct            : FindAddSpec ops.findStudent ops.addStudent
  find_add_other_correct      : FindAddOtherSpec ops.findStudent ops.addStudent
  find_remove_correct         : FindRemoveSpec ops.findStudent ops.removeStudent
  find_remove_other_correct   : FindRemoveOtherSpec ops.findStudent ops.removeStudent
  remove_subset_correct       : RemoveSubsetSpec ops.removeStudent
  has_passed_correct          : HasPassedSpec ops.findStudent ops.hasPassed ops.passed
  count_passed_correct        : CountPassedSpec ops.passed ops.countPassed

  empty_valid                 : EmptyValidGrades ops.emptyDB
  add_preserves_valid         : AddPreservesValidGrades ops.addStudent
  remove_preserves_valid      : RemovePreservesValidGrades ops.removeStudent

  empty_unique_ids            : EmptyUniqueIds ops.emptyDB
  add_preserves_unique_ids    : AddPreservesUniqueIds ops.addStudent
  remove_preserves_unique_ids : RemovePreservesUniqueIds ops.removeStudent


end Specification



section Implementation

/-
# Phase 2: implementation

We now implement the interface using `StudentDB = List Student`. Test the functions, but
remember that testing a few examples does not prove the specifications for all inputs.
-/

def passed (s : Student) : Bool :=
  if s.grade >= 18 then true else false

def emptyDB : StudentDB :=
  []

def addStudent (s : Student) (db : StudentDB) : StudentDB :=
  s :: db

def findStudent (id : Nat) : StudentDB → Option Student
  | [] => none
  | e :: tl => if e.id=id then some e else findStudent id tl

def removeStudent (id : Nat) : StudentDB → StudentDB
  | [] => []
  | e :: tl => if e.id=id
    then removeStudent id tl
    else e :: (removeStudent id tl)

def hasPassed (id : Nat) (db : StudentDB) : Bool :=
  match (findStudent id db) with
  | none => false
  | some s => passed s

def countPassed : StudentDB → Nat
  | [] => 0
  | e :: tl => if passed e then 1+(countPassed tl) else (countPassed tl)

/- We pack the functions of the implementation into `StudentDBOps` structure. -/

def impl : StudentDBOps :=
  { passed        := passed
    emptyDB       := emptyDB
    addStudent    := addStudent
    findStudent   := findStudent
    removeStudent := removeStudent
    hasPassed     := hasPassed
    countPassed   := countPassed }

end Implementation



section Verification

/-
# Phase 3: verification

We prove that the functions of Phase 2 satisfy the specifications of Phase 1.
We prove each specification for the concrete implementations, and at the very end
we assemble the proofs into the contract of `impl`.
Since `impl.findStudent` is, by definition, `findStudent`, Lean accepts one for the other.
-/


/-
__Exercise (difficulty: 2/4)__ Prove that `impl` respects `PassedSpec`.

Hint: Use `by_cases h : 18 ≤ s.grade` to deal with the two cases based on whether
the student has passed the exam. In both cases, `simp [h]` completes the proof.
-/

theorem list_passed_correct : PassedSpec passed := by
  simp[PassedSpec]
  simp[passed]


/-
__Exercise (difficulty: 1/4)__ Prove that `impl` respects `FindEmptySpec`

Hint: the statement holds by computation.
-/

theorem list_find_empty_correct : FindEmptySpec findStudent emptyDB := by
  unfold FindEmptySpec
  unfold findStudent
  unfold emptyDB
  simp


/-
__Exercise (difficulty: 1/4)__ Prove that `impl` respects `FindAddSpec`.

Hint: unfold the spec, intro, and simplify.
-/

theorem list_find_add_correct : FindAddSpec findStudent addStudent := by
  simp[FindAddSpec]
  simp[addStudent]
  simp[findStudent]


/-
__Exercise (difficulty: 2/4)__ Prove that `impl` respects `FindAddOtherSpec`.

Hint: after unfolding and intro, the definition of `findStudent` tests `s.id = id`.
Derive `s.id ≠ id` from the hypothesis.
-/

theorem list_find_add_other_correct : FindAddOtherSpec findStudent addStudent := by
  unfold FindAddOtherSpec
  intro s1 id db
  intro hne
  simp[findStudent, addStudent]
  intro h
  contradiction



/-
__Exercise (difficulty: 2/4)__ Prove that `impl` respects `FindRemoveSpec`.

Hint: induction on `db`. In the inductive case `a :: db`, use `by_cases h : a.id = id`,
and rewrite with the unfolding lemmas.
-/

theorem list_find_remove_correct : FindRemoveSpec findStudent removeStudent := by
  unfold FindRemoveSpec
  intro s db
  -- Utilizzo di induction perché l'implementazione di removeStudent è ricorsiva
  induction db with
  -- Caso lista vuota
  | nil => rfl
  -- Caso lista piena
  -- ih: rimuovere 's' da 'db1' e poi fare una findStudent di 's' restituisce none (s rimosso)
  -- goal: rimuovere 's' da 'a::db1' e poi fare una findStudent di 's' restituisce none (s rimosso)
  | cons a db1 ih =>
    -- Suddivisione per casi (la testa della lista 'a' ha 'id' uguale/diverso da 's')
    by_cases h : a.id=s.id
    . simp[removeStudent, h, ih]
    . simp[findStudent, removeStudent, h, ih]


/-
__Exercise (difficulty: 3/4)__ Prove that `impl` respects `FindRemoveOtherSpec`

Hint: induction on `db`. In the case `a :: db` use `by_cases h : a.id = id`.
* The subcase `a.id = id` can be proved by some simplifications, possibly leading
to a contradictory hypothesis.
* The subcase `a.id ≠ id` can be proved `by_cases` on `a.id = j`, followed by simplifications.
-/

theorem list_find_remove_other_correct : FindRemoveOtherSpec findStudent removeStudent := by
  unfold FindRemoveOtherSpec
  intro id1 id2 db
  intro hne
  induction db with
  | nil => rfl
  | cons a db1 ih =>
    by_cases h : a.id = id1
    . simp[findStudent, removeStudent, h, hne]
    . by_cases h2 : a.id = id2
      . simp[removeStudent, h2]
        simp[findStudent, h]
        rw[ih]
      . simp[removeStudent, h2]
        simp[findStudent, h]
        rw[ih]


/-
__Exercise (difficulty: 3/4)__ Prove that `impl` respects `RemoveSubsetSpec`.

Hint: induction on `db`.  In the case `a :: db` use `by_cases h : a.id = id`.
* The subcase `a.id = id` can be proved by rewriting `a.id = id` in `hs`, followed
by some simplifications, using the induction hypothesis.
* The subcase `a.id ≠ id` can be proved using `rcases hs`.
-/

theorem list_remove_subset_correct : RemoveSubsetSpec removeStudent := by
  unfold RemoveSubsetSpec
  intro s
  intro id
  intro db
  intro hsrem
  induction db with
  | nil =>
    simp[removeStudent] at hsrem
  | cons s2 db' ih =>
    by_cases hcases : s2.id = id
    . rw[<-hcases] at hsrem
      simp[removeStudent] at hsrem
      simp
      right
      apply ih
      rw[<-hcases]
      exact hsrem
    . simp[removeStudent, hcases] at hsrem
      rcases hsrem with c1 | c2
      . simp[c1]
      . simp[c2, ih]


/-
__Exercise (difficulty: 2/4)__ Prove that `impl` respects `HasPassedSpec`.

Hint: unfold `hasPassed` and then proceed by `cases hfind : findStudent id db with`.
The rest is surprisingly simple by `simp`.
-/

theorem list_has_passed_correct : HasPassedSpec findStudent hasPassed passed := by
  unfold hasPassed
  intro id
  intro db
  cases hfind : findStudent id db with
  | none =>
    simp[hfind]
  | some s =>
    simp[hfind]
    intro hps
    unfold PassedSpec
    intro s2
    constructor
    . intro hps2
      simp[passed] at hps2
      simp
      exact hps2
    . intro hs2g
      simp at hs2g
      simp[passed]
      exact hs2g



/-
__Exercise (difficulty: 3/4)__ Prove that `impl` respects `CountPassedSpec`.

Hint: induction on `db`. In the inductive case `a :: db`, proceed by `cases h : passed a`.
The rest of the proof is surprisingly simple.
-/

theorem list_count_passed_correct : CountPassedSpec passed countPassed := by
  unfold CountPassedSpec
  intro db
  induction db with
  | nil =>
    rfl
  | cons s db' ih =>
    cases h : passed s with
    | false =>
      simp[h]
      rw[<-ih]
      simp[countPassed]
      exact h
    | true =>
      simp[h, countPassed]
      rw[ih]
      omega



/-
## Preservation of state invariants
-/

/-
__Exercise (difficulty: 1/4)__ Prove that `impl` respects `EmptyValidGrades`.
-/

theorem list_empty_valid : EmptyValidGrades emptyDB := by
  simp[emptyDB, EmptyValidGrades, ValidGrades]


/-
__Exercise (difficulty: 3/4)__ Prove that `impl` respects `AddPreservesValidGrades`.

Hint: after intros and unfoldings, we have in the context `ht : t ∈ addStudent s db`.
Proceed by `rcases ht`.
-/

theorem list_add_preserves_valid : AddPreservesValidGrades addStudent := by
  unfold AddPreservesValidGrades
  intro s db
  intro h1
  intro h2
  simp at h1
  simp[ValidGrades] at h2
  simp[addStudent, ValidGrades]
  constructor
  . exact h1
  . apply h2


/-
__Exercise (difficulty: 3/4)__ Prove that `impl` respects `RemovePreservesValidGrades`.

After 5 intros, prove that `s ∈ db` by applying `list_remove_subset_correct`.
-/

theorem list_remove_preserves_valid : RemovePreservesValidGrades removeStudent := by
  unfold RemovePreservesValidGrades
  intro id db
  intro h1
  simp[ValidGrades]
  intro s
  intro h2
  simp[ValidGrades] at h1
  apply h1
  apply list_remove_subset_correct
  exact h2


/-
__Exercise (difficulty: 1/4)__ Prove that `impl` respects `EmptyUniqueIds`.
-/

theorem list_empty_unique_ids : EmptyUniqueIds emptyDB := by
  unfold emptyDB
  simp[EmptyUniqueIds, UniqueIds]


/-
__Exercise (difficulty: 4/4)__ Prove that `impl` respects `AddPreservesUniqueIds`.

Hint: after `intro db s hu hf x hx y hy hxy`, transform `hx` and `hy` into memberships in
`s :: db` and use `rcases` on both after simplification. Use `hf` to deduce contradictions.
-/

theorem list_add_preserves_unique_ids : AddPreservesUniqueIds addStudent := by
  unfold AddPreservesUniqueIds
  intro s db
  intro h1
  intro h2
  simp[addStudent]
  simp[UniqueIds]
  intro s1 s2
  intro h3
  intro h4
  intro h5
  simp[UniqueIds] at h1
  rcases h3 with h3l | h3r
  . rcases h4 with h4l | h4r
    . simp[h3l, h4l]
      -- Introduzione di un lemma per applicare h2
    . have h6 : s.id ≠ s2.id := by
        apply h2 s2 h4r
      -- h5 e h6 sono in contraddizione
      rw[h3l] at h5
      contradiction
  . rcases h4 with h4l | h4r
    . rw[h4l] at h5
      have h6 : s.id ≠ s1.id := by
        apply h2 s1 h3r
      rw[Eq.comm] at h5
      contradiction
    . apply h1
      exact h3r
      exact h4r
      exact h5


/-
__Exercise (difficulty: 3/4)__ Prove that `impl` respects `RemovePreservesUniqueIds`.
-/

theorem list_remove_preserves_unique_ids : RemovePreservesUniqueIds removeStudent := by
  unfold RemovePreservesUniqueIds
  intro id db
  intro h1
  simp[UniqueIds] at h1
  unfold UniqueIds
  intro s1 s2
  intro h2
  intro h3
  rcases h2 with ⟨h2l, h2r⟩
  apply h1
  . apply list_remove_subset_correct
    exact h2l
  . apply list_remove_subset_correct
    exact h2r
  . exact h3


/-
## Final result

All programs and proofs can now be packaged into one correctness theorem.

__Exercise (difficulty: 2/4)__ Prove that `impl` satisfies the contract.

Hint: `constructor` produces one goal for each field of the contract; each goal is closed by
`exact` with the theorem proved above (Lean unfolds `impl` to see that `impl.findStudent` is
`findStudent`, and so on).
-/

theorem listStudentDB_correct : StudentDBContract impl := by
  unfold impl
  constructor
  . exact list_passed_correct
  . exact list_find_empty_correct
  . exact list_find_add_correct
  . exact list_find_add_other_correct
  . exact list_find_remove_correct
  . exact list_find_remove_other_correct
  . exact list_remove_subset_correct
  . exact list_has_passed_correct
  . exact list_count_passed_correct
  . exact list_empty_valid
  . exact list_add_preserves_valid
  . exact list_remove_preserves_valid
  . exact list_empty_unique_ids
  . exact list_add_preserves_unique_ids
  . exact list_remove_preserves_unique_ids


/- Finally, note that our correctness proof does not depend on any classical axioms. -/

#print axioms listStudentDB_correct

end Verification



section Detecting_bugs

/-
# Phase 4: specifications as bug detectors

A specification is useful when it rejects wrong implementations. Here we introduce
a few buggy implementations. For each of them, before proving anything, decide which
specification it violates, and try to find a counterexample. Validate it with `#eval`.
-/

/- Bugged version of `addStudent`. -/
def addNothing (_s : Student) (db : StudentDB) : StudentDB :=
  db

/- Bugged version of `removeStudent`. -/
def removeFirst (id : Nat) : StudentDB → StudentDB
  | []      => []
  | s :: ss => if s.id = id then ss else s :: removeFirst id ss

/- Another bugged version of `addStudent`. -/
def removeEverything (_id : Nat) (_db : StudentDB) : StudentDB :=
  []


/-
Each test shows a behaviour that the specification forbids. Now prove it, by showing that the
specification is false for the wrong implementation.

As seen in the lab lecture on predicate logic, do this in 3 steps:
1. assume the specification,
2. instantiate it with a counterexample, and
3. obtain an absurd equation.
-/

/-
__Exercise (difficulty: 2/4)__ Prove that `addNothing` violates `FindAddSpec`.

Hint: after removing the negation and unfolding `FindAddSpec`, define a `Student` record
`s_cex` that will serve as counterexample. Then, apply the universally quantified assumption
in the context to the empty DB and to `s_cex`: you can achieve `none = some s_cex`,
which is a contradiction by computation.
-/

theorem addNothing_violates_find_add : ¬ FindAddSpec findStudent addNothing := by
  intro h
  simp[FindAddSpec, addNothing] at h
  -- Istanziamento di uno studente controesempio
  let s_cex : Student := {id:=1, name:="", grade:=25, laude:=false}
  -- Introduzione nuova ipotesi di appoggio
  -- V1
  have h2 := h s_cex emptyDB
  -- V2
  -- have h2 : findStudent s_cex.id emptyDB = some s_cex := by
    -- exact h s_cex emptyDB
  -- Semplificazione della contraddizione "some s_cex = none"
  simp[findStudent, emptyDB] at h2

/-
__Exercise (difficulty: 2/4)__ Prove that `removeFirst` violates `FindRemoveSpec`.

Hint: after removing the negation and unfolding `FindRemoveSpec`, define a `Student` record
`s_cex` that will serve as counterexample. Then, apply the universally quantified assumption
in the context to the DB containing two instances `s_cex`. You can achieve `some s_cex = none`,
which is a contradiction by computation.

use the database `[bugRecord, bugRecord]` and the identifier `1`; the search finds
`some bugRecord`.
-/

theorem removeFirst_violates_find_remove : ¬ FindRemoveSpec findStudent removeFirst := by
  intro h
  simp[FindRemoveSpec] at h
  let s_cex : Student := {id:=1, name:="", grade:=25, laude:=false}
  have h2 := h s_cex [s_cex, s_cex]
  simp[removeFirst, findStudent] at h2


/-
__Exercise (difficulty: 1/4)__ Prove that `removeEverything` respects `FindRemoveSpec`.

This motivates why we had to extend the specification of `remove` with `FindRemoveOtherSpec`.
-/

theorem removeEverything_passes_find_remove : FindRemoveSpec findStudent removeEverything := by
  unfold FindRemoveSpec
  intro s db
  simp[removeEverything, findStudent]


/-
__Exercise (difficulty: 2/4)__ Prove that `removeEverything` violates the specification of
`FindRemoveOtherSpec`.

Hint: use the database `[bugRecord2]`, remove the identifier `1`, and search for `2`.  You need
a proof that `2 ≠ 1`: `intro h3` and `cases h3`.
-/

theorem removeEverything_violates_find_remove_other :
    ¬ FindRemoveOtherSpec findStudent removeEverything := by
  intro h
  simp[FindRemoveOtherSpec] at h
  let s_cex1 : Student := {id:=1, name:="", grade:=25, laude:=false}
  let s_cex2 : Student := {id:=2, name:="", grade:=25, laude:=false}
  have h2 := h s_cex1.id s_cex2.id [s_cex1, s_cex2]
  simp[removeEverything, findStudent] at h2
  simp[s_cex1, s_cex2] at h2


end Detecting_bugs
