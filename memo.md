

Theorem silly1 : forall (n m o p : nat),
     n = m  ->
     [n;o] = [n;p] ->
     [n;o] = [m;p].
Proof.
   intros n m o p H1 H2. rewrite <- H1. apply H2.
Qed.

Theorem silly2 : forall (n m o p : nat),
     n = m  ->
     (forall (q r : nat), q = r -> [q;o] = [r;p]) ->
     [n;o] = [m;p].
Proof.
  intros n m o p Heq1 Heq2.
  apply Heq2. apply Heq1.
Qed.

Theorem silly2a : forall (n m : nat),
     (n,n) = (m,m)  ->
     (forall (q r : nat), (q,q) = (r,r) -> [q] = [r]) ->
     [n] = [m].
Proof.
  intros n m eq1 eq2.
  apply eq2. apply eq1.  Qed.

Theorem silly_ex :
     (forall n, evenb n = true -> oddb (S n) = true) ->
     evenb 3 = true ->
     oddb 4 = true.
Proof.
   intros Heq1 Heq2.
  apply Heq1. apply Heq2.
Qed.

Theorem silly3_firsttry : forall (n : nat),
     true = beq_nat n 5  ->
     beq_nat (S (S n)) 7 = true.
Proof.
  intros n H.
  simpl.
  symmetry. apply H.
Qed.

Theorem rev_exercise1 : forall (l l' : list nat),
     l = rev l' ->
     l' = rev l.
Proof.
   intros l l' H. 
  Search rev.
  rewrite  H. symmetry. apply rev_involutive.
Qed.

Example trans_eq_example : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  rewrite -> eq1. rewrite -> eq2. reflexivity.  Qed.

Theorem trans_eq : forall (X:Type) (n m o : X),
  n = m -> m = o -> n = o.
Proof.
  intros X n m o eq1 eq2. rewrite -> eq1. apply eq2.
Qed.

Example trans_eq_example' : forall (a b c d e f : nat),
     [a;b] = [c;d] ->
     [c;d] = [e;f] ->
     [a;b] = [e;f].
Proof.
  intros a b c d e f eq1 eq2.
  apply trans_eq with (m:=[c;d]).
  apply eq1. apply eq2.
Qed.

Example trans_eq_exercise : forall (n m o p : nat),
     m = (minustwo o) ->
     (n + p) = m ->
     (n + p) = (minustwo o).
Proof.
  intros n m o p eq1 eq2.
  apply trans_eq with (m:=m). apply eq2. apply eq1.
Qed.

Theorem S_injective : forall (n m : nat),
  S n = S m ->
  n = m.
Proof.
  intros n m H.
  inversion H. reflexivity.
Qed.

Theorem inversion_ex1 : forall (n m o : nat),
  [n; m] = [o; o] ->
  [n] = [m].
Proof.
  intros n m o H.
  inversion H. reflexivity.
Qed.

Theorem inversion_ex2 : forall (n m : nat),
  [n] = [m] ->
  n = m.
Proof.
  intros n m H.
  inversion H. reflexivity.
Qed.

 Example inversion_ex3 : forall (X : Type) (x y z : X) (l j : list X),
   x :: y :: l = z :: j ->
   y :: l = x :: j ->
   x = y.
 Proof.
  intros X x y z l j H1 H2.
  inversion H1. inversion H2.   symmetry. apply H0.
Qed.

Theorem beq_nat_0_l : forall n,
   beq_nat 0 n = true -> n = 0.
Proof.
  intros n Heq.
  destruct n as [|n']. 
  - reflexivity.
  - inversion Heq.
Qed.

Theorem inversion_ex4 : forall (n : nat),
  S n = O ->
  2 + 2 = 5.
Proof.
  intros n contra.
  inversion contra.
Qed.
Example inversion_ex6 : forall (X : Type)
                          (x y z : X) (l j : list X),
  x :: y :: l = [] ->
  y :: l = z :: j ->
  x = z.
Proof.
  intros X x y z l j contra.
   inversion contra.
Qed.

Theorem f_equal : forall (A B : Type) (f: A -> B) (x y: A),
  x = y -> f x = f y.
Proof. intros A B f x y eq. rewrite eq.  reflexivity.  Qed.


Theorem S_inj : forall (n m : nat) (b : bool),  
     beq_nat (S n) (S m) = b  ->                
     beq_nat n m = b.                           
Proof.                                          
  intros n m b H. simpl in H. apply H.  Qed.    


Theorem silly3' : forall (n : nat),                      
  (beq_nat n 5 = true -> beq_nat (S (S n)) 7 = true) ->  
  true = beq_nat n 5  ->                                 
  true = beq_nat (S (S n)) 7.                            
Proof.                                                   
  intros n eq H.                                         
  symmetry in H. apply eq in H. symmetry in H.           
  apply H.  Qed.                                         

Theorem plus_n_n_injective : forall n m,     
     n + n = m + m ->                        
     n = m.                                  
Proof.                                       
  intros n. induction n as [| n'].           
  - intros m H. simpl in H. destruct m as [|m'].
    + reflexivity.
    +  simpl in H. inversion H.
  - intros m H. destruct m as [|m'].
    + simpl in H. inversion H.
    +  simpl in H. inversion H as [H1]. rewrite <- plus_n_Sm in H1. rewrite <- plus_n_Sm in H1.
       inversion H1 as [H2]. apply IHn' in H2. rewrite H2. reflexivity.
Qed.

Theorem double_injective : forall n m,                   
     double n = double m ->                              
     n = m.                                              
Proof.                                                   
  intros n. induction n as [| n'].                       
  - intros m eq.  simpl in eq.
    destruct m as [|m'].
    + reflexivity.
    + simpl in eq. inversion eq.
  - intros m eq.
    destruct m as [|m'].
    + simpl in eq. inversion eq.
    + simpl in eq. inversion eq as [H]. apply IHn' in H. rewrite H. reflexivity.
Qed.

Theorem double_injective_take2 : forall n m,   
     double n = double m ->                    
     n = m.                                    
Proof.                                         
  intros n m.                                  
  (* [n] and [m] are both in the context *)    
  generalize dependent n.                      
  induction m as [|m' IHm'].
  -  intros n eq. destruct n as [|n'].
     +  reflexivity.
     +  simpl in eq. inversion eq.
  - intros n eq. destruct n as [|n'].
    + simpl in eq. inversion eq.
    + simpl in eq. inversion eq as [H]. apply  IHm' in H. rewrite H. reflexivity.
Qed.

Theorem beq_nat_true : forall n m,                          
    beq_nat n m = true -> n = m.                            
Proof.                                                      
  intros n.
  induction n as [|n' IHn'].
  - intros m eq.  destruct m as [|m'].
   + reflexivity.
   + simpl in eq. inversion eq.
  - intros m eq. destruct m as [|m'].
   + simpl in eq. inversion eq.
   + simpl in eq. apply IHn' in eq. rewrite eq. reflexivity.
Qed.

Theorem beq_id_true : forall x y,    
  beq_id x y = true -> x = y.        
Proof.                               
  intros [m] [n]. simpl. intros H.
  assert(H': m=n). { apply beq_nat_true.  apply H. }
  rewrite H'. reflexivity.
Qed.

Theorem nth_error_after_last: forall (n : nat) (X : Type) (l : list X),            
     length l = n ->                                                               
     nth_error l n = None.                                                         
Proof.                                                                             
  intros n X l.
  generalize dependent n.
  induction l as [|x' l' IHl'].
  - intros n eq. simpl in eq. rewrite <- eq. simpl. reflexivity.
  - intros n eq. destruct n as [|n'].
    +  simpl in eq. inversion eq.
    +  simpl in eq. inversion eq as [H].
       simpl. rewrite H. apply IHl'. apply H.
Qed.

Definition square n := n * n.

Lemma square_mult : forall n m, square (n * m) = square n * square m.
Proof.
  intros n m.
  simpl. 
 unfold square.
  rewrite  mult_assoc.   rewrite  mult_assoc.
assert (H : n * m * n = n * n * m).
 { rewrite mult_comm. rewrite mult_assoc. reflexivity. }
 rewrite H. reflexivity.
Qed.
Check mult_assoc.

Definition foo (x: nat) := 5.

Fact silly_fact_1 : forall m, foo m + 1 = foo (m + 1) + 1.
Proof.
  intros m.
  simpl.
  reflexivity.
Qed.

Definition bar x :=
  match x with
  | O => 5
  | S _ => 5
  end.

Fact silly_fact_2_FAILED : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  simpl. (* Does nothing! *)
Abort.


Fact silly_fact_2 : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  destruct m.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

Fact silly_fact_2' : forall m, bar m + 1 = bar (m + 1) + 1.
Proof.
  intros m.
  unfold bar.
  destruct m.
  - reflexivity.
  - reflexivity.
Qed.

Definition sillyfun (n : nat) : bool :=
  if beq_nat n 3 then false
  else if beq_nat n 5 then false
  else false.

Theorem sillyfun_false : forall (n : nat),
  sillyfun n = false.
Proof.
  intros n. unfold sillyfun.
  destruct (beq_nat n 3).
  -  reflexivity.
  -  destruct (beq_nat n 5).
    +  reflexivity.
    + reflexivity.
Qed.

Theorem combine_split : forall X Y (l : list (X * Y)) l1 l2,
  split l = (l1, l2) ->
  combine l1 l2 = l.
Proof.
  intros X Y l.
  induction l as [|(x,y) l' IHl'].
  + intros.  inversion H. reflexivity.
  + intros.  simpl in H. destruct ( split  l') as [lx' ly'] .
      inversion H. simpl. Search cons.  apply f_equal. apply IHl'.
       reflexivity.
Qed.

Definition sillyfun1 (n : nat) : bool :=
  if beq_nat n 3 then true
  else if beq_nat n 5 then true
  else false.

Theorem sillyfun1_odd_FAILED : forall (n : nat),
     sillyfun1 n = true ->
     oddb n = true.
Proof.
  intros n eq.
  unfold sillyfun1 in eq.
  destruct  (beq_nat n 3). (* ??? *)
Abort.
 
Theorem sillyfun1_odd : forall (n : nat),
     sillyfun1 n = true ->
     oddb n = true.
Proof.
  unfold sillyfun1.
  intros  n eq. 
  destruct (beq_nat n 3) eqn:Heqn3.
  - apply beq_nat_true in Heqn3. rewrite Heqn3. reflexivity.
  - destruct (beq_nat n 5) eqn:Heqn5.
    +  apply beq_nat_true in Heqn5. rewrite Heqn5. reflexivity.
    +  inversion eq.
Qed.
Locate beq_nat_true.

Theorem bool_fn_applied_thrice :
  forall (f : bool -> bool) (b : bool),
  f (f (f b)) = f b.
Proof.
  intros f b.
  destruct (f b) eqn:Hfb.
  - destruct (f true) eqn:Hft.
     + apply Hft.
     + destruct (f false) eqn:Hff.
        *  reflexivity.
        *  destruct b. rewrite Hfb in Hft. inversion Hft. rewrite Hfb in Hff. inversion Hff.
  - destruct (f false) eqn:Hff.
    +   destruct b eqn:Hb. apply Hfb.  rewrite Hfb in Hff. inversion Hff.
    +  apply Hff.
Qed.

Theorem beq_nat_sym : forall (n m : nat),
  beq_nat n m = beq_nat m n.
Proof.
   intros n.
   induction n as [|n' IHn'].
   - intros .
      destruct m.
      + reflexivity.
      +  reflexivity.
   - intros.
     destruct m.
     + reflexivity.
     + simpl. apply IHn'.
Qed.
(*
  destruct  (beq_nat n m) eqn:bnnm.
  - apply beq_nat_true in bnnm. rewrite bnnm. apply beq_nat_refl.
  - 
    destruct n. 
     + destruct m.
         * inversion bnnm.
         * reflexivity.
      +  destruct m.
          * reflexivity.
          * simpl. simpl in bnnm.
 inversion bnnm.
*)  
  
Theorem beq_nat_trans : forall n m p,
  beq_nat n m = true ->
  beq_nat m p = true ->
  beq_nat n p = true.
Proof.
  intros n m p H1 H2.
  apply beq_nat_true in H2. rewrite  <- H2. apply H1.
Qed.

Lemma length_0_is_nil : forall X (l : list X),
  length l = 0 -> l = [].
Proof. intros X l H.
  induction l. reflexivity.
  inversion H.
Qed.
 

Definition split_combine_statement : Prop :=
  forall X Y  (lx :list X) (ly : list Y),   length lx = length ly -> split(combine lx ly) = (lx , ly).
Theorem split_combine : split_combine_statement.
Proof.
  unfold split_combine_statement.
  intros X Y lx.
  induction lx as [|x' lx' IHl'].
   - intros. simpl in H. symmetry in H. apply length_0_is_nil in H. rewrite H. reflexivity.
   - intros.  
     destruct ly as [|y' ly'].
     + inversion H.
     + simpl in H. Print combine.
      assert(Hc: combine(x'::lx')(y'::ly') = (x',y')::combine lx' ly'). { simpl. reflexivity. }
      rewrite Hc.  inversion H. apply IHl' in H1.  simpl. rewrite H1. reflexivity.
Qed.

Theorem filter_exercise : forall (X : Type) (test : X -> bool)  
                             (x : X) (l lf : list X),           
     filter test l = x :: lf ->                                 
     test x = true.                                             
Proof.                                                          
  intros X test x l.
  generalize dependent x.
  induction l as [|x' l' IHl'].
  -  intros. simpl in H. inversion H.
  -  intros. 
     destruct (test x') eqn: testx.
     +  simpl in H.  rewrite testx in H. inversion H.  rewrite H1 in testx. apply testx.
     + simpl in H. rewrite testx in H. apply IHl' with lf. apply H.
Qed.
Fixpoint forallb {X} (test : X -> bool) (l: list X) : bool :=
 match l with
  | [] => true
  | x :: l' => if (test x) then forallb test l' else false
end.

Example forallb_test_1 : forallb oddb [1;3;5;7;9] = true.
Proof. reflexivity. Qed.
Example forallb_test_2: forallb negb [false; false] = true.
Proof. reflexivity.  Qed.
Example forallb_test_3 : forallb evenb [0;2;4;5] = false.
Proof. reflexivity. Qed.
 
Fixpoint existsb {X} (test : X -> bool) (l : list X) : bool :=
  match l with
  | [] => false
  | x :: l' => if (test x) then true else existsb test l'
 end.

Example existsb_test_1: existsb (beq_nat 5) [0;2;3;6] = false.
Proof. reflexivity. Qed.
Example existsb_test_2: existsb (andb true) [true;true;false] = true.
Proof. reflexivity. Qed.
Example existsb_test_3: existsb oddb [2;0;0;0;0;3] = true.
Proof. reflexivity. Qed.
Example existsb_test_4: existsb evenb [] = false.
Proof. reflexivity. Qed.

Definition existsb' {X} (test: X -> bool) (l: list X) : bool :=
  negb (forallb (fun x => negb (test x)) l).

Example existsb'_test_1: existsb' (beq_nat 5) [0;2;3;6] = false.
Proof. reflexivity. Qed.
Example existsb'_test_2: existsb' (andb true) [true;true;false] = true.
Proof. reflexivity. Qed.
Example existsb'_test_3: existsb' oddb [2;0;0;0;0;3] = true.
Proof. reflexivity. Qed.
Example existsb'_test_4: existsb' evenb [] = false.
Proof. reflexivity. Qed.

Print fold.

Definition forallb' {X} (test : X -> bool) (l : list X) : bool :=
  fold (fun (x : X) (b : bool) => andb (test x) b) l true.  

Example forallb'_test_1 : forallb' oddb [1;3;5;7;9] = true.
Proof. reflexivity. Qed.
Example forallb'_test_2: forallb' negb [false; false] = true.
Proof. reflexivity.  Qed.
Example forallb'_test_3 : forallb' evenb [0;2;4;5] = false.
Proof. reflexivity. Qed.


--------------------------------------
Require Export Tactics.

Check 3 = 3.
Check 3 = 4.

Check forall n : nat, n = 2.

Theorem plus_2_2_is_4 :
  2 + 2 = 4.
Proof. reflexivity.  Qed.

Definition plus_fact : Prop  :=  2 + 2 = 4.
Check plus_fact.
Theorem plus_fact_is_true :
  plus_fact.
Proof. reflexivity.  Qed.

Definition is_three (n : nat) : Prop :=
  n = 3.
Check is_three.
Check (is_three 2).

Definition injective {A B} (f : A -> B) :=
  forall x y : A, f x = f y -> x = y.

Lemma succ_inj : injective S.
Proof.
  intros n m H. inversion H. reflexivity.
Qed.

Check eq.
Check @eq.
Print eq.

Example and_example : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
  Print and.
  (* split *)
   apply conj.
  - reflexivity.
  - reflexivity.
Qed.

Lemma and_intro : forall A B : Prop, A -> B -> A /\ B.
Proof.
  intros A B HA HB.
  apply conj. apply HA.
  apply HB.
Qed.

Example and_exercise :
  forall n m : nat, n + m = 0 -> n = 0 /\ m = 0.
Proof.
  intros n m H.
  split.
  - destruct m. 
   + rewrite <- plus_n_O in H. apply H.
   +  rewrite <- plus_n_Sm in H.  inversion H.
  - destruct n.
    + simpl in H.  apply H.
    + simpl in H. inversion H.
Qed.

Check and_intro.
Check conj.

Example and_example' : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
  apply and_intro.
  - (* 3 + 4 = 7 *) reflexivity.
  - (* 2 + 2 = 4 *) reflexivity.
Qed.

Locate and_intro.
Locate conj.

Lemma and_example2 :
  forall n m : nat, n = 0 /\ m = 0 -> n + m = 0.
Proof.
  (* WORKED IN CLASS *)
  intros n m H.
  destruct H as [Hn Hm].
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

Lemma and_example2' :
  forall n m : nat, n = 0 /\ m = 0 -> n + m = 0.
Proof.
  intros n m [Hn Hm].
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.


Lemma and_example2'' :
  forall n m : nat, n = 0 -> m = 0 -> n + m = 0.
Proof.
  intros n m Hn Hm.
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

Lemma and_example3 :
  forall n m : nat, n + m = 0 -> n * m = 0.
Proof.
  intros n m H.
  assert (H' : n = 0 /\ m = 0).
  { apply and_exercise. apply H. }
  destruct H' as [Hn Hm].
  rewrite Hn. reflexivity.
Qed.

Lemma proj1 : forall P Q : Prop,
  P /\ Q -> P.
Proof.
  intros P Q [HP _].
  apply HP.  Qed.

Lemma proj2 : forall P Q : Prop,
  P /\ Q -> Q.
Proof.
  intros P Q [_ HQ].
  apply HQ.
Qed.

Theorem and_commut : forall P Q : Prop,
  P /\ Q -> Q /\ P.
Proof.
  intros P Q [HP HQ].
  split. apply HQ. apply HP.
Qed.

Theorem and_assoc : forall P Q R : Prop,
  P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
  intros. 
  destruct H as [HP [HQ HR]].
  split.
  - split.
   + apply HP.
   + apply HQ.
 - apply HR.
Qed.

Lemma or_example :
  forall n m : nat, n = 0 \/ m = 0 -> n * m = 0.
Proof.
  (* This pattern implicitly does case analysis on
     [n = 0 \/ m = 0] *)
  intros n m [Hn | Hm].
  - (* Here, [n = 0] *)
    rewrite Hn. reflexivity.
  - (* Here, [m = 0] *)
    rewrite Hm. rewrite <- mult_n_O.
    reflexivity.
Qed.

Lemma or_intro : forall A B : Prop, A -> A \/ B.
Proof.
  intros A B HA.
  apply or_introl.
  (* left. *)
  apply HA.
Qed.

Lemma zero_or_succ :
  forall n : nat, n = 0 \/ n = S (pred n).
Proof.
  intros n. destruct n. 
  - left. reflexivity.
  - right. reflexivity.
Qed.

Lemma mult_eq_0 :
  forall n m, n * m = 0 -> n = 0 \/ m = 0.
Proof.
  intros n m H.
  destruct n. left. reflexivity.
  destruct m. right.  reflexivity.
  simpl in H. 
  inversion H.
Qed.


  
