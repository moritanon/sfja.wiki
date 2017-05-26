
Inductive day : Type :=
 | monday : day
 | tuesday : day
 | wednesday : day
 | thursday : day
 | friday : day
 | saturday : day
 | sunday : day.

Definition next_weekday (d:day) : day :=
  match d with
  | monday => tuesday
  | tuesday => wednesday
  | wednesday => thursday
  | thursday => friday
  | friday => monday
  | saturday => monday
  | sunday => monday
 end.

Compute (next_weekday friday).

Compute (next_weekday (next_weekday saturday)).

Example test_next_weekday:
 (next_weekday (next_weekday saturday)) = tuesday.
Proof.
 simpl. reflexivity.
Qed.

Inductive bool : Type :=
 | true : bool
 | false : bool.

Definition negb (b:bool) : bool :=
 match b with
 | true => false
 | false => true
end.

Definition andb (b1: bool) (b2: bool) : bool :=
  match b1 with
  | true => b2
  | false => false
 end.

Definition orb (b1: bool) (b2: bool) : bool :=
 match b1 with
 | true => true
 | false => b2
 end.

Example test_orb1:  (orb true  false) = true.
Proof. simpl. reflexivity. Qed.
Example test_orb2:  (orb false false) = false.
Proof. simpl. reflexivity.  Qed.
Example test_orb3:  (orb false true)  = true.
Proof. simpl. reflexivity.  Qed.
Example test_orb4:  (orb true  true)  = true.
Proof. simpl. reflexivity.  Qed.

Infix "&&" := andb.
Infix "||" := orb.

Example test_orb5:  false || false || true = true.
Proof. simpl. reflexivity. Qed.

Definition nandb (b1:bool)(b2:bool):bool :=
(* match b1 with
 | true => match b2 with
                 | true => false
                 | false => true
                end
 | false => true
 end. *)
negb (b1 && b2).

Example test_nandb1:               (nandb true false) = true.
Proof. simpl. reflexivity.  Qed.
Example test_nandb2:               (nandb false false) = true.
Proof. simpl. reflexivity.  Qed.
Example test_nandb3:               (nandb false true) = true.
Proof. simpl. reflexivity.  Qed.
Example test_nandb4:               (nandb true true) = false.
Proof. simpl. reflexivity.  Qed.

Definition andb3 (b1:bool) (b2:bool) (b3:bool) : bool :=
(*  b1 && b2 && b3. *)
match b1 with
  |true => b2 && b3
  |false => false
 end.

Example test_andb31:                 (andb3 true true true) = true.
Proof. simpl. reflexivity.  Qed.
Example test_andb32:                 (andb3 false true true) = false.
Proof. simpl. reflexivity.  Qed.
Example test_andb33:                 (andb3 true false true) = false.
Proof. simpl. reflexivity.  Qed.
Example test_andb34:                 (andb3 true true false) = false.
Proof. compute.  reflexivity.  Qed.

Check true.

Check (negb true).

Check negb.

Module Playground1.

Inductive nat : Type :=
  | O : nat
  | S : nat -> nat.

Definition pred (n:nat) : nat :=
  match n with
  | O => O
  | S n' => n'
end.

End Playground1.

Definition minustwo (n:nat) : nat :=
 match n with
 | O => O
 | S O => O
 | S (S n') => n'
end.

Check (S (S (S (S O)))).
Check (minustwo 4).
Compute (minustwo 4).

Check S.
Check pred.

Locate eq.
Check eq.
Print eq.
Search eq.

Example testand111:
andb true false = false.
Show Proof.
compute.
Show Proof.
  apply eq_refl.
Show Proof.
Qed.

Check (false = false).
Locate "=".
(* Print (false = false). *)


Fixpoint evenb (n:nat) : bool :=
  match n with
   | O => true
   | S O => false
   | S (S n') => evenb n'
 end.

Definition oddb (n:nat) : bool   :=   negb (evenb n).

Example test_oddb1:    oddb 1 = true.
Proof. reflexivity. Qed.
 Example test_oddb2:    oddb 4 = false.
Proof. reflexivity. Qed.

Module Playground2.

Fixpoint plus (n : nat) (m : nat) : nat :=
  match n with
    | O => m
    | S n' => S (plus n' m)
  end.

Compute (plus 3 2).


Fixpoint mult (n m: nat) : nat :=
  match n with 
  | O => O
  | S n' => plus m (mult n' m)
 end.

Example test_mult1: (mult 3 3) = 9.
Proof. reflexivity. Qed.

Fixpoint minus (n m:nat) : nat :=
 match n, m with 
  | O, _ => O
  | S _,  O => n
  | S n', S m' => minus n' m'
 end.

End Playground2.


Fixpoint exp (base power : nat) : nat :=
  match power with
   | O => S O
   | S p => mult base (exp base p)
 end.

Fixpoint factorial (n:nat) :nat :=
 match n with
  | O => S O
  | S n' => mult n (factorial n')
 end.

Example test_factorial1:          (factorial 3) = 6.
Proof. reflexivity. Qed.
Example test_factorial2:          (factorial 5) = (mult 10 12).
Proof. reflexivity. Qed.

Notation "x + y" := (plus x y)
                       (at level 50, left associativity)
                       : nat_scope.
Notation "x - y" := (minus x y)
                       (at level 50, left associativity)
                       : nat_scope.
Notation "x * y" := (mult x y)
                       (at level 40, left associativity)
                      : nat_scope.

Check ((0 + 1) + 1).

Fixpoint beq_nat (n m : nat) : bool :=
  match n with
  | O => match m with
         | O => true
         | S m' => false
         end
  | S n' => match m with
            | O => false
            | S m' => beq_nat n' m'
            end
  end.

Fixpoint leb (n m:nat) : bool :=
 match n with
  | O => true
  | S n' => match m with
                 | O => false
                 | S m' => leb n' m'
               end
 end.

Example test_leb1:             (leb 2 2) = true.
Proof. simpl. reflexivity.  Qed.
Example test_leb2:             (leb 2 4) = true.
Proof. simpl. reflexivity.  Qed.
Example test_leb3:             (leb 4 2) = false.
Proof. simpl. reflexivity.  Qed.

Definition blt_nat (n m:nat) : bool :=
  negb (leb m n).

Example test_blt_nat1:             (blt_nat 2 2) = false.
Proof. reflexivity. Qed.
Example test_blt_nat2:             (blt_nat 2 4) = true.
Proof. reflexivity. Qed.
Example test_blt_nat3:             (blt_nat 4 2) = false.
Proof. reflexivity. Qed.

Theorem plus_O_n : forall n : nat, 0 + n = n.
Proof.
  intros n. simpl. reflexivity.  Qed.

Theorem plus_1_l : forall n:nat, 1 + n = S n.
Proof.
  intros n. reflexivity.  Qed.

Theorem mult_0_l : forall n:nat, 0 * n = 0.
Proof.
  intros n. reflexivity.  Qed.

Theorem plus_n_O : forall n, n = n + 0.
Proof. 
  intros n. simpl.
 induction n. simpl. reflexivity.
 simpl. rewrite <- IHn. reflexivity.
Qed.

Theorem plus_id_example : forall n m:nat,
  n = m ->
  n + n = m + m.
Proof.
  intros n m H.
  rewrite H. reflexivity.
  Qed.

Theorem plus_id_exercise : forall n m o : nat,
  n = m -> m = o -> n + m = m + o.
Proof.
  intros n m o H1 H2.
  rewrite H1. rewrite <- H2. reflexivity.
Qed.

Theorem mult_0_plus : forall n m : nat,
  (0 + n) * m = n * m.
Proof.
  intros n m. rewrite plus_O_n. 
  reflexivity.
Qed.

Theorem mult_S_1 : forall n m : nat,
  m = S n ->
  m * (1 + n) = m * m.
Proof.
  intros n m H.
  rewrite plus_1_l. rewrite <- H. reflexivity.
Qed.


Theorem plus_1_neq_0_firsttry : forall n : nat,
  beq_nat (n + 1) 0 = false.
Proof.
  intros n.
  simpl.  (* does nothing! *)
Abort.

Theorem plus_1_neq_0 : forall n : nat,
  beq_nat (n + 1) 0 = false.
Proof.
  intros n.
  destruct n as [|n'].
  {simpl. reflexivity. }
  {simpl. reflexivity. }
Qed.

Theorem negb_involutive : forall b : bool,
  negb (negb b) = b.
Proof.
  intros b. destruct b.
  - reflexivity.
  - reflexivity.
Qed.

Theorem andb_commutative : forall b c, andb b c = andb c b.
Proof.
  intros b c. destruct b.
  - destruct c.
    + reflexivity.
    + reflexivity.
  - destruct c.
    + reflexivity.
    + reflexivity.
Qed.

Theorem andb_commutative' : forall b c, andb b c = andb c b.
Proof.
  intros b c. destruct b.
  { destruct c.
    { reflexivity. }
    { reflexivity. } }
  { destruct c.
    { reflexivity. }
    { reflexivity. } }
Qed.

Theorem andb3_exchange :
  forall b c d, andb (andb b c) d = andb (andb b d) c.
Proof.
  intros b c d.
  destruct b.
  - destruct c.
    { destruct d.
      - reflexivity.
      - reflexivity. }
   { destruct d.
      - reflexivity.
      - reflexivity. }
 - destruct c.
   {destruct d.
     -reflexivity.
     -reflexivity. }
   {destruct d. 
     -reflexivity.
     - reflexivity. }
Qed.


Theorem plus_1_neq_0' : forall n : nat,
  beq_nat (n + 1) 0 = false.
Proof.
  intros n. destruct n as [|n'].
  - reflexivity.
  - reflexivity.
Qed.

(*
Fixpoint div_nat (n m : nat) : nat :=
  match (leb n m) with
  | true  => O
  | false => S (div_nat (minus n m) m)
 end.
*)

Theorem identity_fn_applied_twice :
  forall (f : bool -> bool),
  (forall (x : bool), f x = x) ->
  forall (b : bool), f (f b) = b.
Proof.
  intros f.
  intros H.
  intros b. 
  rewrite H. rewrite H. reflexivity.
Qed. 

Theorem negation_fn_applied_twice :
  forall (f : bool -> bool),
  (forall (x : bool), f x = negb x) ->
  forall (b : bool), f (f b) = b.
Proof.
  intros f H.
  intros b.
 rewrite H.
 rewrite H.
 destruct b.
 - reflexivity.
 - reflexivity.
Qed.

Inductive bin : Type :=
 | X : bin
 | F : bin -> bin
 | T : bin -> bin.


Fixpoint incr (b : bin) : bin :=
 match b with
  | X => T X
  | F b' => T b'
  | T b'' => F (incr b'')
 end.

Fixpoint bin2nat (b:bin) : nat :=
 match b with
   | X => O
   | F b' => 2 * (bin2nat b')
   | T b'' => 1 + 2 * (bin2nat b'')
  end.

Compute (incr (incr (incr X))).


Example incr_test1 : incr X = T X.
Proof. reflexivity. Qed.


Example incr_test2 : incr (incr X) = F (T X).
Proof. reflexivity. Qed.
Example incr_test3 : incr (incr (incr X)) = T (T X).
Proof. reflexivity. Qed.


Example bin2nat_0 : bin2nat X  = 0. 
Proof. reflexivity. Qed.
Example bin2nat_1 : bin2nat (incr X)  = 1. 
Proof. reflexivity. Qed.
Example bin2nat_2 : bin2nat (incr (incr X))  = 2.
Proof. reflexivity. Qed.
Example bin2nat_3 : bin2nat (incr (incr (incr X)))  = 3.
Proof. reflexivity. Qed.
ーーーーーーーーーーーーー
Require Export Basics.

Theorem plus_n_O_firsttry : forall n:nat,
  n = n + 0.
Proof.
 intros n.
 simpl.
 Abort.

Theorem plus_n_O_secondtry : forall n:nat,
  n = n + 0.
Proof.
  intros n. destruct n as [| n'].
  - (* n = 0 *)
    simpl. reflexivity.
  - (* n = S n' *)
   simpl.
   Abort.

Theorem plus_n_O : forall n:nat, n = n + 0.
Proof.
  intros n. induction n as [| n' IHn'].
 - (* n = 0 *) simpl. reflexivity.
 - (* n = S n' *) simpl.  rewrite <- IHn'. reflexivity.
Qed.

Theorem minus_diag : forall n,
  minus n n = 0.
Proof.
 intros n.
 induction n as [|n' IHn'].
 - (* n = 0 *) simpl. reflexivity.
 - (* n = S n' *) simpl. assumption.
Qed.

Theorem mult_0_r : forall n:nat,
  n * 0 = 0.
Proof.
  intros n.
  induction n as [|n' IHn'].
 -  simpl. reflexivity.
 -  simpl. assumption.
Qed.

Theorem plus_n_Sm : forall n m : nat,
  S (n + m) = n + (S m).
Proof.
 intros n m.
 induction n as [|n' IHn'].
 -  simpl. reflexivity.
 - simpl. rewrite IHn'. reflexivity.
Qed.

Theorem plus_comm : forall n m : nat,
  n + m = m + n.
Proof.
 intros n m.
 induction n as [|n' IHn'].
 -  simpl.  rewrite <- plus_n_O. reflexivity.
 -  simpl. rewrite IHn'. rewrite plus_n_Sm. reflexivity.
Qed.

Theorem plus_assoc : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
 intros n m p.
 induction n as [|n' IHn'].
 - simpl. reflexivity.
 - simpl. rewrite IHn'. reflexivity.
Qed.


Fixpoint double (n:nat) :=
  match n with
  | O => O
  | S n' => S (S (double n'))
  end.

Lemma double_plus : forall n, double n = n + n .
Proof.
  intros n.
  induction n as [|n' IHn'].
  -  simpl. reflexivity.
  - simpl. rewrite IHn'.  rewrite plus_n_Sm. reflexivity.
Qed.

Theorem evenb_S : forall n : nat,
  evenb (S n) = negb (evenb n).
Proof.
  intros n. induction n as [|n' IHn'].
  - simpl. reflexivity.
  -   destruct n' as [| n''].
   + reflexivity.
   + rewrite -> IHn'.  rewrite -> negb_involutive. simpl. reflexivity.
Qed.

Theorem mult_0_plus' : forall n m : nat,
  (0 + n) * m = n * m.
Proof.
  intros n m.
  assert (H: 0 + n = n). { reflexivity. }
  rewrite -> H.
  reflexivity.  Qed.

Theorem mult_0_plus'' : forall n m : nat,
  (0 + n) * m = n * m.
intros n m.
simpl. reflexivity. Qed.

Theorem plus_rearrange : forall n m p q : nat,
  (n + m) + (p + q) = (m + n) + (p + q).
Proof.
 intros. assert(n+m=m+n)as H.  rewrite plus_comm. reflexivity.  rewrite H. reflexivity.
Qed.

Theorem plus_swap : forall n m p : nat,
  n + (m + p) = m + (n + p).
Proof.
intros. rewrite plus_comm. assert (H:n+p=p+n) . rewrite plus_comm. reflexivity. rewrite H.
rewrite plus_assoc. reflexivity. Qed.

Theorem mult_S_r : forall n m : nat,
  n * S m = n + n * m.
Proof. intros n m.
induction n as [|n' IHn'].
- simpl. reflexivity.
- simpl. rewrite IHn'. rewrite plus_swap. reflexivity.
Qed. 

Theorem mult_comm : forall m n : nat,
  m * n = n * m.
Proof.
 intros n m.
 induction n as [|n' IHn'].
 - simpl. rewrite mult_0_r. reflexivity.
 -  simpl. rewrite mult_S_r. rewrite IHn'. reflexivity.
Qed.

Theorem leb_refl : forall n:nat,
  true = leb n n.
Proof. 
(* 帰納法が必要でした *)
intros n.  induction n as [|n' IHn'].
- reflexivity.
- simpl. apply IHn'. 
Qed.

Theorem zero_nbeq_S : forall n:nat,
  beq_nat 0 (S n) = false.
Proof.
 (* 簡約だけで行けるはず... *)
intros n. simpl. reflexivity.
Qed.

Theorem andb_false_r : forall b : bool,
  andb b false = false.
Proof.
 intros b.
 destruct b.
 - reflexivity.
 - reflexivity.
Qed.

Theorem plus_ble_compat_l : forall n m p : nat,
  leb n m = true -> leb (p + n) (p + m) = true.
Proof.
 intros n m p H.
 induction p as [|p' IHp'].
 - simpl. rewrite H. reflexivity.
 - simpl. rewrite IHp'. reflexivity.
Qed.

Theorem S_nbeq_0 : forall n:nat,
  beq_nat (S n) 0 = false.
Proof.
  intros n.
  destruct n.
  - reflexivity.
  - reflexivity.
Qed.

Theorem all3_spec : forall b c : bool,
    orb
      (andb b c)
      (orb (negb b)
               (negb c))
  = true.
Proof.
  intros b c.
  destruct b.
  - destruct c.
    + reflexivity.
    + reflexivity.
  - destruct c.
    + reflexivity.
    + reflexivity.
Qed.

Theorem mult_plus_distr_r : forall n m p : nat,
  (n + m) * p = (n * p) + (m * p).
Proof.
  intros n m p.
  induction n as [|n' IHn'].
  -  simpl. reflexivity.
  -  simpl. rewrite IHn'.  rewrite plus_assoc. reflexivity.
Qed.

Theorem mult_assoc : forall n m p : nat,
  n * (m * p) = (n * m) * p.
Proof.
  intros n m p.
  induction n as [|n' IHn'].
  -  simpl. reflexivity.
  -  simpl. rewrite IHn'. rewrite mult_plus_distr_r. reflexivity.
Qed.

Theorem beq_nat_refl : forall n : nat,
  true = beq_nat n n.
Proof.
  intros n. induction n as [|n' IHn'].
  - reflexivity.
  - simpl. rewrite IHn'. reflexivity.
Qed.

Theorem plus_swap' : forall n m p : nat,
  n + (m + p) = m + (n + p).
Proof.
  intros n m p.
  rewrite plus_assoc.
  rewrite plus_assoc.
(*  assert (n + m = m + n) as H. { rewrite plus_comm. reflexivity. }
  rewrite H. reflexivity.
Qed. *)
  replace (m + n) with (n + m). reflexivity.
  rewrite plus_comm. reflexivity.
Qed.

 Fixpoint nat2bin (n : nat) : bin :=
  match n with 
  | O => X
  | S n' => incr(nat2bin n')
 end.

(*
Lemma bin_incr_eq_nat_S : forall (n:nat)(b:bin), 
bin2nat  b = n -> bin2nat (incr b) = S n.
 intros n b H.
 induction b as [|b'|b''].
 -  rewrite <- H. simpl. reflexivity.
 -  simpl.  rewrite <-H.  rewrite <- plus_n_O.
    simpl. rewrite <- plus_n_O. reflexivity.
 - simpl. rewrite <- H. rewrite <- plus_n_O. simpl. 
   rewrite <- plus_n_O. *) 

Lemma nat_S_eq_incr_bin : forall (n:nat)(b:bin), 
  nat2bin n = b -> nat2bin (S n) = incr b.
Proof.
  intros n b H.
  destruct n. 
  - simpl. rewrite <- H. simpl. reflexivity.
  - rewrite <- H. simpl. reflexivity.
Qed.  

Theorem nat_bin_commute: forall n:nat,
   nat2bin (S n) = incr (nat2bin n).
Proof.
  intros n.
  induction n as [|n' IHn'].
  -  simpl. reflexivity.
  -  simpl. rewrite <- IHn'. reflexivity.
Qed.

(*
Lemma b_eq_n__incr_b_eq_S_n: forall b n,
  bin2nat b = n -> bin2nat(incr b) = S n.
Proof.
  intros b n H.
  destruct b.
  - simpl.  rewrite <- H. reflexivity.
  - simpl. rewrite <- plus_n_O. rewrite <- H. simpl. rewrite <- plus_n_O.
    reflexivity.
  - simpl in H.  *)

Lemma S_incr_eq: forall b:bin,
bin2nat(incr b) = S (bin2nat b).
Proof.
  intros b.
  induction b as [|b'|b'' IHb''].
  -  simpl. reflexivity.
  -  simpl. rewrite <- plus_n_O. reflexivity.
  -  simpl. rewrite <- plus_n_O. rewrite <- plus_n_O.
     rewrite IHb''.  simpl. rewrite <- plus_n_Sm. reflexivity.
Qed.

Theorem bin_nat_involutive : forall n : nat,
  bin2nat(nat2bin(n))  = n.
Proof.
  intros n.
  induction n as [|n' IHn'].
  - simpl. reflexivity.
  - simpl.  rewrite S_incr_eq.  rewrite IHn'.
    reflexivity.
Qed.

Definition normalize (b : bin) : bin :=
  nat2bin(bin2nat(b)) .

Example normalize_0 :
  normalize(X) = X.
Proof. reflexivity. Qed.

Example normalize_1 :
  normalize(T X) = T X.
Proof. reflexivity. Qed.

Example normalize_x :
  normalize(F (F X)) =  X.
Proof. reflexivity. Qed.

----------------------------------------------

Require Export Induction.
Module NatList.

Inductive natprod : Type :=
 | pair : nat -> nat -> natprod.

Check (pair 3 5).

Definition fst (p : natprod) : nat :=
  match p with
  |pair x y => x
 end.

Definition snd (p : natprod) : nat :=
  match p with
  |pair x y => y
 end.

Compute (fst (pair 3 5)).
Compute (snd (pair 3 5)).

Notation "( x , y )" := (pair x y).

Compute (fst (3,5)).

Definition fst' (p : natprod) : nat :=
  match p with
  | (x, _) => x
 end.
Definition snd' (p : natprod) : nat :=
  match p with
  | (_, y) => y
 end.

Definition swap_pair (p : natprod) : natprod :=
  match p with
   | (x,y) => (y,x)
 end.
Theorem surjective_pairing' : forall (n m : nat),
  (n,m) = (fst (n,m), snd (n,m)).
Proof.
  reflexivity. Qed.

Theorem surjective_pairing_stuck : forall (p : natprod),
  p = (fst p, snd p).
Proof.
 intros p.
 Abort.

Theorem surjective_pairing : forall (p : natprod),
  p = (fst p, snd p).
Proof.
  intros p.
  destruct p as [n m].
  reflexivity.
Qed.

Theorem snd_fst_is_swap : forall (p : natprod),
  (snd p, fst p) = swap_pair p.
Proof.
 intros p. 
 destruct p as [n m].
 reflexivity.
Qed.

Theorem fst_swap_is_snd : forall (p : natprod),
  fst (swap_pair p) = snd p.
Proof.
  intros p.
  destruct p.
  reflexivity.
Qed.

Inductive natlist : Type :=
  | nil  : natlist
  | cons : nat -> natlist -> natlist.

Definition mylist := cons 1 (cons 2 (cons 3 nil)).

Notation "x :: l" := (cons x l)
                     (at level 60, right associativity).
Notation "[ ]" := nil.
Notation "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..).

Definition mylist1 := 1 :: (2 :: (3 :: nil)).
Definition mylist2 := 1 :: 2 :: 3 :: nil.
Definition mylist3 := [1;2;3].

Fixpoint repeat (n count : nat) : natlist :=
  match count with
   | O => nil
   | S count' =>  n :: (repeat n count')
  end.

Compute (repeat 10 3).

Fixpoint length (l:natlist) : nat :=
  match l with
  | nil => O
  | h :: t => S (length t)
  end.

Example repeat_length :
  length ((repeat 10 3)) = 3.
Proof. reflexivity. Qed.

Fixpoint app (l1 l2 : natlist) : natlist :=
  match l1 with
  | nil => l2
  | h :: t => h :: (app t l2)
 end.

Notation "x ++ y" := (app x y)
                     (right associativity, at level 60).

Example test_app1:             [1;2;3] ++ [4;5] = [1;2;3;4;5].
Proof. reflexivity.  Qed.
Example test_app2:             nil ++ [4;5] = [4;5].
Proof. reflexivity.  Qed.
Example test_app3:             [1;2;3] ++ nil = [1;2;3].
Proof. reflexivity.  Qed.

Definition hd (default:nat) (l:natlist) : nat :=
  match l with
  | nil => default
  | h :: t => h
  end.

Definition tl (l:natlist) : natlist :=
  match l with
  | nil => nil
  | h :: t => t
  end.

Example test_hd1:             hd 0 [1;2;3] = 1.
Proof. reflexivity.  Qed.
Example test_hd2:             hd 0 [] = 0.
Proof. reflexivity.  Qed.
Example test_tl:              tl [1;2;3] = [2;3].
Proof. reflexivity.  Qed.
Example test_tl2:              tl [] = [].
Proof.  reflexivity. Qed.

Fixpoint nonzeros (l:natlist) : natlist :=
  match l with
   | nil => nil
   | h :: t =>  match h with
                     | O => nonzeros t
                     | _ => h ::nonzeros t
                    end
 end.

Example test_nonzeros:
  nonzeros [0;1;0;2;3;0;0] = [1;2;3].
Proof. compute. 
 reflexivity.
Qed.

Fixpoint oddmembers (l:natlist) : natlist :=
 match l with
  | nil => nil
  | h :: t => match (oddb h) with
                   | true => h :: (oddmembers  t)
                   | _ => oddmembers t
                  end
 end.

Example test_oddmembers:
  oddmembers [0;1;0;2;3;0;0] = [1;3].
Proof. reflexivity. Qed.

Definition countoddmembers (l:natlist) : nat :=
    length (oddmembers l).

Example test_countoddmembers1:
  countoddmembers [1;0;3;1;4;5] = 4.
Proof. reflexivity. Qed.

(*Fixpoint alternate (l1 l2 : natlist) : natlist :=
  match l1 with
   | nil => l2
   | h1 :: t1 =>
         match l2 with
          | nil => l1
          | h2 :: t2 => h1 :: h2 :: (alternate t1 t2)
         end
  end. *)

(* Decreasing Error! 
Fixpoint alternate (l1 l2 : natlist) : natlist :=
  match l1 with
  | nil => l2
  | h :: t => h :: alternate l2 t
 end. *)
Fixpoint alternate (l1 l2 : natlist) : natlist :=
  match l1, l2 with
  | nil, _ => l2
  | _, nil => l1
  | h1 :: t1, h2 :: t2 => h1::h2::(alternate t1 t2)
 end.
Example test_alternate1:
  alternate [1;2;3] [4;5;6] = [1;4;2;5;3;6].
Proof. reflexivity. Qed.

Example test_alternate2:
  alternate [1] [4;5;6] = [1;4;5;6].
Proof.  reflexivity. Qed.

Example test_alternate3:
  alternate [1;2;3] [4] = [1;4;2;3].
Proof. reflexivity. Qed.

Example test_alternate4:
  alternate [] [20;30] = [20;30].
Proof. reflexivity. Qed.


Definition bag := natlist.


Fixpoint count (v:nat) (s:bag) : nat :=
 match s with
  | nil => O
  | h :: t => match (beq_nat h v) with
                  | true => S (count v t)
                  | false => count v t
                 end
 end.

Example test_count1:              count 1 [1;2;3;1;4;1] = 3.
Proof. reflexivity. Qed.

Definition sum : bag -> bag -> bag :=
  app.

Example test_sum1:              count 1 (sum [1;2;3] [1;4;1]) = 3.
Proof. reflexivity. Qed.

Definition add (v:nat) (s:bag) : bag := v :: s.
Example test_add1:                count 1 (add 1 [1;4;1]) = 3.
Proof. reflexivity. Qed.
Example test_add2:                count 5 (add 1 [1;4;1]) = 0.
Proof. reflexivity. Qed.

Definition member (v:nat) (s:bag) : bool :=
  negb (leb  (count v s) 0).

Example test_member1:             member 1 [1;4;1] = true.
Proof. reflexivity. Qed.
Example test_member2:             member 2 [1;4;1] = false.
Proof. reflexivity. Qed.

Fixpoint remove_one (n:nat)(l:natlist)  : natlist :=
  match l with 
   | nil => nil
   | h :: t => match (beq_nat h  n) with
                    | true => t
                    | false => h :: (remove_one n t)
                   end
 end.
Example test_remove_one1:
  count 5 (remove_one 5 [2;1;5;4;1]) = 0.
Proof. reflexivity. Qed.

Example test_remove_one2:
  count 5 (remove_one 5 [2;1;4;1]) = 0.
Proof. reflexivity. Qed.

Example test_remove_one3:
  count 4 (remove_one 5 [2;1;4;5;1;4]) = 2.
Proof. reflexivity. Qed.

Example test_remove_one4:
  count 5 (remove_one 5 [2;1;5;4;5;1;4]) = 1.
Proof. reflexivity. Qed.

Fixpoint remove_all (v:nat)(l:natlist): natlist :=
 match l with
 | nil => nil
 | h :: t => match (beq_nat h v) with
                  | true => remove_all v t
                  | false => h :: (remove_all v t)
                end
 end.

Example test_remove_all1:  count 5 (remove_all 5 [2;1;5;4;1]) = 0.
Proof. reflexivity. Qed.

Example test_remove_all2:  count 5 (remove_all 5 [2;1;4;1]) = 0.
Proof. reflexivity. Qed.
Example test_remove_all3:  count 4 (remove_all 5 [2;1;4;5;1;4]) = 2.
Proof. reflexivity. Qed.
Example test_remove_all4:  count 5 (remove_all 5 [2;1;5;4;5;1;4;5;1;4]) = 0.
Proof. reflexivity. Qed.

Fixpoint subset (s1:bag) (s2:bag) : bool :=
  match s1 with 
   | nil => true
   | h :: t => match (member h s2) with
                    | true => subset t (remove_one h s2)
                    | false => false
                    end
end.

Example test_subset1:              subset [1;2] [2;1;4;1] = true.
Proof. reflexivity. Qed.
Example test_subset2:              subset [1;2;2] [2;1;4;1] = false.
Proof. reflexivity. Qed.
 

Theorem nil_app : forall l:natlist,
  [] ++ l = l.
Proof. reflexivity. Qed.

Theorem tl_length_pred : forall l:natlist,
  pred (length l) = length (tl l).
Proof. intros l.
  destruct l.
- reflexivity.
- simpl.  reflexivity.
Qed. 


Theorem app_assoc : forall l1 l2 l3 : natlist,
  (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3).
Proof.
 intros l1 l2 l3.
 induction l1 as [|n1 l1' IHl1].
 - simpl. reflexivity.
 - simpl. rewrite IHl1. reflexivity.
Qed.

Theorem app_length : forall l1 l2 : natlist,
  length (l1 ++ l2) = (length l1) + (length l2).
Proof.
  intros l1 l2.
  induction l1 as [|n1 l1' IHl1'].
  -  reflexivity.
  - simpl. rewrite IHl1'. reflexivity.
Qed.

Fixpoint rev (l:natlist) : natlist :=
  match l with
  | nil    => nil
  | h :: t => rev t ++ [h]
  end.

Example test_rev1:            rev [1;2;3] = [3;2;1].
Proof. reflexivity.  Qed.
Example test_rev2:            rev nil = nil.
Proof. reflexivity.  Qed.

Theorem rev_length_firsttry : forall l : natlist,
  length (rev l) = length l.
Proof.
  intros l. induction l as [| n l' IHl'].
  - (* l = [] *)
    reflexivity.
  - (* l = n :: l' *)
    (* This is the tricky case.  Let's begin as usual
       by simplifying. *)
    simpl.  rewrite <- IHl'.
Abort.

Theorem rev_length : forall l : natlist,
  length (rev l) = length l.
Proof.
  intros l. induction l as [|n l' IHl'].
  -  simpl. reflexivity.
  -  simpl. rewrite app_length. simpl.  rewrite IHl'. 
     rewrite plus_comm. reflexivity.
Qed.

Theorem app_nil_r : forall l : natlist,
  l ++ [] = l.
Proof.
  intros l.
  induction l as [|n l' IHl'].
  - simpl. reflexivity.
  - simpl. rewrite IHl'. reflexivity.
Qed.

Theorem app_nil_r2 : forall l : natlist,
  l ++ [] = l.
Proof.
  intros l.
  destruct l.
  - reflexivity.
  - (* statck! *) Abort.

Theorem rev_app_distr: forall l1 l2 : natlist,
  rev (l1 ++ l2) = rev l2 ++ rev l1.
Proof.
  intros l1 l2.
  induction l1 as [|n l1 IHl1'].
  -  simpl. rewrite app_nil_r. reflexivity.
  -  simpl. rewrite IHl1'. rewrite app_assoc.  reflexivity.
Qed.

Theorem rev_involutive : forall l : natlist,
  rev (rev l) = l.
Proof.
 intros l.
 induction l as [|n l' IHl'].
 -  simpl. reflexivity.
 - simpl.  rewrite rev_app_distr. rewrite IHl'.  simpl. reflexivity.
Qed.

Theorem app_assoc4 : forall l1 l2 l3 l4 : natlist,
  l1 ++ (l2 ++ (l3 ++ l4)) = ((l1 ++ l2) ++ l3) ++ l4.
Proof.
 intros.
 rewrite app_assoc. rewrite app_assoc. reflexivity.
Qed.

Lemma nonzeros_app : forall l1 l2 : natlist,
  nonzeros (l1 ++ l2) = (nonzeros l1) ++ (nonzeros l2).
Proof.
  intros l1 l2.
  induction l1 as [|n l1' IHl1'].
  - simpl. reflexivity.
  - destruct n.
    +  simpl. rewrite IHl1'. reflexivity.
    +  simpl. rewrite IHl1'. reflexivity.
Qed.

Fixpoint beq_natlist (l1 l2 : natlist) : bool :=
  match l1, l2 with
   | nil, nil => true
   | _, nil => false
   | nil, _ => false
   | n1::l1', n2::l2' => match beq_nat n1 n2 with
                                | true => beq_natlist l1' l2'
                                | false => false
                               end
  end.

Example test_beq_natlist1 :
  (beq_natlist nil nil = true).
Proof. reflexivity. Qed.

Example test_beq_natlist2 :
  beq_natlist [1;2;3] [1;2;3] = true.
Proof. reflexivity. Qed.

Example test_beq_natlist3 :
  beq_natlist [1;2;3] [1;2;4] = false.
Proof. reflexivity. Qed.

Theorem beq_natlist_refl : forall l:natlist,
  true = beq_natlist l l.
Proof.
  intros l.
  induction l as [|n l' IHl'].
  -  simpl. reflexivity.
  - simpl. rewrite <- beq_nat_refl. rewrite IHl'. reflexivity.
Qed.

Theorem count_member_nonzero : forall (s : bag),
  leb 1 (count 1 (1 :: s)) = true.
Proof.
 intros s.
 destruct s.
 -  simpl. reflexivity.
 - simpl.  reflexivity.
Qed.

Theorem ble_n_Sn : forall n,
  leb n (S n) = true.
Proof.
 intros n.
 induction n as [|n' IHn']. 
 - reflexivity.
 - simpl. rewrite IHn'. reflexivity.
Qed.

Theorem remove_decreases_count: forall (s : bag),
  leb (count 0 (remove_one 0 s)) (count 0 s) = true.
Proof.
  intros s.
  induction s as [|n s' IHs'].
  -  simpl. reflexivity.
  -  destruct n.
    +  simpl.   rewrite ble_n_Sn. reflexivity.
    +  simpl. rewrite IHs'. reflexivity.
Qed.

Theorem bag_count_add : forall (s1 s2:bag),
  count 0 (sum s1 s2) = (count 0 s1) + (count 0 s2).
Proof.
  intros s1 s2.
  induction s1 as [|n1 s1' IHs1'].
  -  simpl. reflexivity.
  -  destruct n1.
    + simpl. rewrite IHs1'. reflexivity.
    +  simpl. rewrite IHs1'. reflexivity.
Qed.

Theorem rev_injective : forall (l1 l2:natlist),
  rev l1 = rev l2 -> l1 = l2.
Proof. intros l1 l2 H.
rewrite <- rev_involutive. rewrite <- H. rewrite rev_involutive. reflexivity.
Qed.

Theorem rev_injective_i : forall (l1 l2:natlist),
  rev l1 = rev l2 -> l1 = l2.
Proof. 
  intros l1.
  induction l1 as [|n1 l1' IHl1'].
  - intros.  rewrite <- rev_involutive.  rewrite <- H.  simpl. reflexivity.
  - intros.  simpl in H. rewrite <- rev_involutive. rewrite <- H.
     rewrite rev_app_distr. simpl. rewrite rev_involutive. reflexivity.
Qed.
(* destructでいいのか？ *)
Theorem rev_injective_2 : forall (l1 l2:natlist),
  rev l1 = rev l2 -> l1 = l2.
Proof. 
  intros l1.
  destruct l1 as [|n1 l1'].
  - intros.  rewrite <- rev_involutive.  rewrite <- H.  simpl. reflexivity.
  - intros.  simpl in H. rewrite <- rev_involutive. rewrite <- H.
     rewrite rev_app_distr. simpl. rewrite rev_involutive. reflexivity.
Qed.
(* まあでもこれって本質的にrev_injectiveと変わらんよね *)

Inductive natoption : Type :=
  | Some : nat -> natoption
  | None : natoption.

Fixpoint nth_error (l:natlist) (n:nat) : natoption :=
  match l with
  | nil => None
  | a :: l' => match beq_nat n O with
               | true => Some a
               | false => nth_error l' (pred n)
               end
  end.

Example test_nth_error1 : nth_error [4;5;6;7] 0 = Some 4.
Proof. reflexivity. Qed.
Example test_nth_error2 : nth_error [4;5;6;7] 3 = Some 7.
Proof. reflexivity. Qed.
Example test_nth_error3 : nth_error [4;5;6;7] 9 = None.
Proof. reflexivity. Qed.

Fixpoint nth_error' (l:natlist) (n:nat) : natoption :=
  match l with
  | nil => None
  | a :: l' => if beq_nat n O then Some a
               else nth_error' l' (pred n)
  end.
Definition option_elim (d : nat) (o : natoption) : nat :=
  match o with
  | Some n' => n'
  | None => d
  end.

Definition hd_error (l:natlist) : natoption :=
  match l with
  | nil => None
  | h :: t => Some h
  end.


Example test_hd_error1 : hd_error [] = None.
Proof. reflexivity. Qed.
Example test_hd_error2 : hd_error [1] = Some 1.
Proof. reflexivity. Qed.
Example test_hd_error3 : hd_error [5;6] = Some 5.
Proof. reflexivity. Qed.


Theorem option_elim_hd : forall (l:natlist) (default:nat),
  hd default l = option_elim default (hd_error l).
Proof.
  intros l default.
  destruct l.
  - reflexivity.
  - reflexivity.
Qed.

End NatList.
Inductive id : Type :=
  | Id : nat -> id.

Definition beq_id x1 x2 :=
  match x1, x2 with
  | Id n1, Id n2 => beq_nat n1 n2
  end.

Theorem beq_id_refl : forall x, true = beq_id x x.
Proof.
  intros x. 
  destruct x.
  simpl. rewrite <- beq_nat_refl. reflexivity.
Qed.

Module PartialMap.
Export NatList.

Inductive partial_map : Type :=
  | empty  : partial_map
  | record : id -> nat -> partial_map -> partial_map.

Definition update (d : partial_map)
                  (key : id) (value : nat)
                  : partial_map :=
  record key value d.

Fixpoint find (key : id) (d : partial_map) : natoption :=
  match d with
  | empty         => None
  | record k v d' => if beq_id key k
                     then Some v
                     else find key d'
  end.

Theorem update_eq :
  forall (d : partial_map) (k : id) (v: nat),
    find k (update d k v) = Some v.
Proof.
   intros d k v .
   destruct k. simpl. rewrite <- beq_nat_refl. reflexivity.
Qed.

Theorem update_neq :
  forall (d : partial_map) (m n : id) (o: nat),
    beq_id m n = false -> find m (update d n o) = find m d.
Proof.
   intros.
   simpl. rewrite H. reflexivity.
Qed.
End PartialMap.
   

--------------------------------------------------------------------
(* Require Export Lists. *)
(*
If a required module depends on other modules then the latters are automatically required beforehand. 
However their contents is not automatically visible.
 If you want a module M required in a module N to be automatically visible when N is required, you should use Require Export M in your module N.

あるモジュールが別のモジュールに依存してるとします。
そとのき、後者のモジュールは前者のモジュールに自動的に必要とされます。
しかしながら、それらの内容まで自動的に可視にはなりません。
もし、モジュールNの中で可視になるように必要とされる、モジュールMが欲しければ、
「Require Export M」 をモジュールNの中で使用するべきです。
*)
Inductive list (X:Type) : Type :=
  | nil : list X
  | cons : X -> list X -> list X.

Check nil.
Check cons.
Check (cons nat 2 (cons nat 1 (nil nat))).

Fixpoint repeat (X : Type) (x : X) (count : nat) : list X :=
  match count with
   | O => nil X
   | S n' => cons X x  (repeat X x n')
  end.


Example test_repeat1 :
  repeat nat 4 2 = cons nat 4 (cons nat 4 (nil nat)).
Proof. reflexivity.  Qed.

Example test_repeat2 :
  repeat bool false 1 = cons bool false (nil bool).
Proof. reflexivity.  Qed. 

Module MumbleGrumble.
Inductive mumble : Type :=
  | a : mumble
  | b : mumble -> nat -> mumble
  | c : mumble.

Inductive grumble (X:Type) : Type :=
  | d : mumble -> grumble X
  | e : X -> grumble X.

(* Check (d (b a 5)). エラー  grumbleは多相的な型であり、コンストラクタは全て型引数を必要とする。*)
Check (d mumble (b a 5)).  (* OK *)
Check (d bool (b a 5)).    (* OK d の 型引数は mumbleである必要はない*)
Check (e bool true).
Check (e mumble (b a 5)).
(* Check (e bool (b a 5)). e は型引数 X のインスタンスを引数にとって、
grumble Xのインスタンスを生成するコンストラクタ 
型引数がboolであるならば、boolのインスタンスを渡さなければならない*)

Check c.
End MumbleGrumble.


Fixpoint repeat' X x count : list X :=
  match count with
   | O =>  nil X
   | S count' => cons X x (repeat' X x count')
  end.

Check repeat.
Check repeat'.

Definition list123' :=
  cons _ 1 (cons _ 2 (cons _ 3 (nil _))).


Arguments nil {X}.
Arguments cons {X} _ _.
Arguments repeat {X} x count.

Fixpoint repeat''' {X : Type} (x : X) (count : nat) : list X :=
  match count with
  | 0        => nil
  | S count' => cons x (repeat''' x count')
  end.

Definition list123'' := cons 1 (cons 2 (cons 3 nil)). 

Fixpoint repeat'''' {X} (x : X) (count : nat) : list X :=
  match count with
  | 0        => nil
  | S count' => cons x (repeat''' x count')
  end. (* これも可能 *)

Inductive list' {X:Type} : Type :=
  | nil' : list'
  | cons' : X -> list' -> list'.


Fixpoint app {X : Type} (l1 l2 : list X)
             : (list X) :=
  match l1 with
   | nil => l2
   | cons x  l1' => cons x  (app l1' l2)
 end.

Fixpoint rev {X:Type} (l:list X) : list X :=
  match l with
  | nil => nil 
  | cons h t => app (rev t) (cons h nil)
 end.

Fixpoint length {X : Type} (l : list X) : nat :=
  match l with
  | nil => 0
  | cons _ t => S (length t)
 end.

Example test_rev1 :
  rev (cons 1 (cons 2 nil)) = (cons 2 (cons 1 nil)).
Proof. reflexivity.  Qed.

Example test_rev2:
  rev (cons true nil) = cons true nil.
Proof. reflexivity.  Qed.

Example test_length1: length (cons 1 (cons 2 (cons 3 nil))) = 3.
Proof. reflexivity.  Qed.

Check nil.

Definition mynil' : list nat := nil.

Definition mynil2' := @nil nat.

Notation "x :: y" := (cons x y)
                     (at level 60, right associativity).
Notation "[ ]" := nil.
Notation "[ x ; .. ; y ]" := (cons x .. (cons y []) ..).
Notation "x ++ y" := (app x y)
                     (at level 60, right associativity).

Definition list123''' := [1; 2; 3].

Theorem app_nil_r : forall (X:Type), forall l:list X,
  l ++ [] = l.
Proof.
  intros X l.
  induction l as [|x l' IHl'].
  -  reflexivity.
  - simpl. rewrite IHl'. reflexivity.
Qed.

Theorem app_assoc : forall A (l m n:list A),
  l ++ m ++ n = (l ++ m) ++ n.
Proof.
  intros A l m n.
  induction l as [|a l' IHl'].
  -  simpl. reflexivity.
  -  simpl. rewrite IHl'. reflexivity.
Qed.

Lemma app_length : forall (X:Type) (l1 l2 : list X),
  length (l1 ++ l2) = length l1 + length l2.
Proof.
  intros X l1 l2.
  induction l1 as [|x l1' IHl1'].
  - simpl. reflexivity.
  - simpl. rewrite IHl1'. reflexivity.
Qed.

Theorem rev_app_distr: forall X (l1 l2 : list X),
  rev (l1 ++ l2) = rev l2 ++ rev l1.
Proof.
  intros X l1 l2.
  induction l1 as [|x l1' IHl1'].
  - simpl. rewrite app_nil_r. reflexivity.
  - simpl. rewrite IHl1'. rewrite app_assoc. reflexivity.
Qed.

Theorem rev_involutive : forall X : Type, forall l : list X,
  rev (rev l) = l.
Proof.
  intros X l.
  induction l as [|x l' IHl'].
  -  simpl. reflexivity.
  - simpl. rewrite rev_app_distr.  simpl. rewrite IHl'. reflexivity.
Qed.

Inductive prod (X Y : Type) : Type :=
| pair : X -> Y -> prod X Y.

Arguments pair {X} {Y} _ _.


Notation "( x , y )" := (pair x y).

Notation "X * Y" := (prod X Y) : type_scope.

Definition fst {X Y : Type} (p : X * Y) : X :=
  match p with
  | (x, y) => x
  end.

Definition snd {X Y : Type} (p : X * Y) : Y :=
  match p with
  | (x, y) => y
  end.


Fixpoint combine {X Y : Type} (lx : list X) (ly : list Y)
           : list (X*Y) :=
  match lx, ly with
  | [], _ => []
  | _, [] => []
  | x :: tx, y :: ty => (x, y) :: (combine tx ty)
  end. 