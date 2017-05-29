Require Export Lists.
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

(* list (nat * bool)  
 [(1,false);(2,false)] *)
 Compute (combine [1;2] [false;false;true;true]).

Fixpoint split {X Y : Type} (l : list (X*Y))
               : (list X) * (list Y) :=
 match l with
  | nil => (@nil X, @nil Y)
  |(x, y) :: l' => match split l' with
                        | (lx, ly) => (x :: lx, y :: ly)
                       end
 end.

Example test_split:
  split [(1,false);(2,false)] = ([1;2],[false;false]).
Proof.
  reflexivity. Qed.



Inductive option (X:Type) : Type :=
  | Some : X -> option X
  | None : option X.

Arguments Some {X} _.
Arguments None {X}.

Fixpoint nth_error {X : Type} (l : list X) (n : nat)
                   : option X :=
  match l with
  | [] => None
  | a :: l' => if beq_nat n O then Some a else nth_error l' (pred n)
  end.  

Example test_nth_error1 : nth_error [4;5;6;7] 0 = Some 4.
Proof. reflexivity. Qed.
Example test_nth_error2 : nth_error [[1];[2]] 1 = Some [2].
Proof. reflexivity. Qed.
Example test_nth_error3 : nth_error [true] 2 = None.
Proof. reflexivity. Qed.

Definition hd_error {X : Type} (l : list X) : option X
  := match l with
     | nil => None
     | h :: t => Some h
     end.

Check @hd_error.

Example test_hd_error1 : hd_error [1;2] = Some 1.
Proof. reflexivity. Qed.

Example test_hd_error2 : hd_error  [[1];[2]]  = Some [1].
Proof. reflexivity. Qed.

Definition doit3times {X:Type} (f:X->X) (n:X) : X :=         
  f (f (f n)).                                               


Check @doit3times.

Fixpoint doitanytimes {X:Type} (f:X->X) (n:X)(times: nat) :=
  match times with
  | O => n
  | S n' => doitanytimes f (f n) n'
  end.

Compute (doitanytimes S 1 10).

Example test_doit3times: doit3times minustwo 9 = 3.                             
Proof. reflexivity.  Qed.                                                       
                                                                                
Example test_doit3times': doit3times negb true = false.                         
Proof. reflexivity.  Qed.                                                       

Fixpoint filter {X:Type} (test: X->bool) (l:list X)           
                : (list X) :=                                 
  match l with                                                
  | []     => []                                              
  | h :: t => if test h then h :: (filter test t)             
                        else       filter test t              
  end.                                                        

Example test_filter1: filter evenb [1;2;3;4] = [2;4].           
Proof. reflexivity.  Qed.                                       
                                                                
Definition length_is_1 {X : Type} (l : list X) : bool :=        
  beq_nat (length l) 1.                                         
                                                                
Example test_filter2:                                           
    filter length_is_1                                          
           [ [1; 2]; [3]; [4]; [5;6;7]; []; [8] ]               
  = [ [3]; [4]; [8] ].                                          
Proof. reflexivity.  Qed.                                       

Definition countoddmembers' (l:list nat) : nat :=                        
  length (filter oddb l).                                                
                                                                         
Example test_countoddmembers'1:   countoddmembers' [1;0;3;1;4;5] = 4.    
Proof. reflexivity.  Qed.                                                
Example test_countoddmembers'2:   countoddmembers' [0;2;4] = 0.          
Proof. reflexivity.  Qed.                                                
Example test_countoddmembers'3:   countoddmembers' nil = 0.              
Proof. reflexivity.  Qed.                                                

Example test_anon_fun' :
  doitanytimes (fun n => n * n) 2 4 = 256 * 256.
Proof. reflexivity. Qed.

Example test_filter2':                                                                
    filter (fun l => beq_nat (length l) 1)                                            
           [ [1; 2]; [3]; [4]; [5;6;7]; []; [8] ]                                     
  = [ [3]; [4]; [8] ].                                                                
Proof. reflexivity.  Qed.                                                             

Definition filter_even_gt7 (l : list nat) : list nat
  := filter (fun n => andb (negb (leb n 7)) (evenb n)) l.

Example test_filter_even_gt7_1 :                          
  filter_even_gt7 [1;2;6;9;10;3;12;8] = [10;12;8].        
Proof. reflexivity. Qed.

Example test_filter_even_gt7_2 :                      
  filter_even_gt7 [5;2;6;19;129] = [].                
Proof. reflexivity. Qed.

Definition partition {X : Type}               
                    (test : X -> bool)       
                    (l : list X)             
  : list X * list X
  := ((filter test l), (filter (fun x => negb (test x)) l)).

Example test_partition1: partition oddb [1;2;3;4;5] = ([1;3;5], [2;4]).
Proof. reflexivity. Qed.

Example test_partition2: partition (fun x => false) [5;9;0] = ([], [5;9;0]).
Proof. reflexivity.  Qed.

Fixpoint map {X Y:Type} (f:X->Y) (l:list X) : (list Y) :=              
  match l with                                                         
  | []     => []                                                       
  | h :: t => (f h) :: (map f t)                                       
  end.                                                                 

Example test_map1: map (fun x => plus 3 x) [2;0;2] = [5;3;5].          
Proof. reflexivity.  Qed.                                              

Example test_map2:                                        
  map oddb [2;1;2;5] = [false;true;false;true].           
Proof. reflexivity.  Qed.                                 

Lemma map_app : forall (X Y : Type) (f : X -> Y) (l1 l2: list X),           
    map f (l1 ++ l2) = (map f l1) ++ (map f l2).
Proof.   
 intros X Y f l1 l2.
 induction l1 as [|x1 l1' IHl1'].
 - simpl. reflexivity.
 - simpl. rewrite IHl1'. reflexivity.
Qed.

Theorem map_rev : forall (X Y : Type) (f : X -> Y) (l : list X),           
  map f (rev l) = rev (map f l).                                           
Proof.                                                                     
  intros X Y f l.
  induction l as [|x l' IHl'].
  - reflexivity.
  - simpl.  rewrite map_app. rewrite IHl'. reflexivity.
Qed.

Fixpoint flat_map {X Y:Type} (f:X -> list Y) (l:list X)  
                   : (list Y) :=                         
  match l with
  | [] => []
  | x :: l' => (f x) ++ (flat_map f l')
  end.

Example test_flat_map1:                                  
  flat_map (fun n => [n;n;n]) [1;5;4]                    
  = [1; 1; 1; 5; 5; 5; 4; 4; 4].                         
Proof.
  reflexivity. Qed.

Definition option_map {X Y : Type} (f : X -> Y) (xo : option X)       
                      : option Y :=                                   
  match xo with                                                       
    | None => None                                                    
    | Some x => Some (f x)                                            
  end.                                                                


Fixpoint fold {X Y:Type} (f: X->Y->Y) (l:list X) (b:Y)
                         : Y :=
  match l with
  | nil => b
  | h :: t => f h (fold f t b)
  end.

Example fold_example1 :
  fold mult [1;2;3;4] 1 = 24.
Proof. reflexivity. Qed.

Example fold_example2 :
  fold andb [true;true;false;true] true = false.
Proof. reflexivity. Qed.

Example fold_example3 :
  fold app  [[1];[];[2;3];[4]] [] = [1;2;3;4].
Proof. reflexivity. Qed.

Definition constfun {X: Type} (x: X) : nat->X :=
  fun (k:nat) => x.

Definition ftrue := constfun true.

Example constfun_example1 : ftrue 0 = true.
Proof. reflexivity. Qed.

Example constfun_example2 : (constfun 5) 99 = 5.
Proof. reflexivity. Qed.

  
Module Exercises.

Definition fold_length {X : Type} (l : list X) : nat :=
  fold (fun _ n => S n) l 0.
Example test_fold_length1 : fold_length [4;7;0] = 3.
Proof. reflexivity. Qed.


Theorem fold_length_correct : forall X (l : list X),
  fold_length l = length l.
Proof.
  intros X l. induction l as [|x l' IHl'].
  -  reflexivity.
  - simpl.  unfold fold_length. unfold fold_length in IHl'. simpl.
     rewrite IHl'. reflexivity.
Qed.

Definition fold_map {X Y:Type} (f : X -> Y) (l : list X) : list Y :=
 fold (fun x l' => (f x) :: l') l nil.
Theorem fold_map_correct : forall X Y (l : list X) (f : X -> Y),
  fold_map f l = map f l.
Proof.
  intros X Y l f.
  unfold fold_map.
  
  induction l as [|x' l' IHl'].
  - reflexivity.
  -  simpl. rewrite IHl'. reflexivity.
Qed.


Definition prod_curry {X Y Z : Type}
  (f : X * Y -> Z) (x : X) (y : Y) : Z := f (x, y).

Definition prod_uncurry {X Y Z : Type}
  (f : X -> Y -> Z) (p : X * Y) : Z := 
  match p with
   | (x, y) => f x y
  end.

Example test_map2: map (fun x => plus 3 x) [2;0;2] = [5;3;5].
Proof. reflexivity.  Qed. 

Check @prod_curry.
Check @prod_uncurry.

Theorem uncurry_curry : forall (X Y Z : Type)
                        (f : X -> Y -> Z)
                        x y,
  prod_curry (prod_uncurry f) x y = f x y.
Proof.
  intros X Y Z f x y.
  reflexivity.
Qed.
Theorem curry_uncurry : forall (X Y Z : Type)
                        (f : (X * Y) -> Z) (p : X * Y),
  prod_uncurry (prod_curry f) p = f p.
Proof.
  intros X Y Z f p.
  destruct p.  reflexivity.
Qed.

Module Church.
Definition nat := forall X : Type, (X -> X) -> X -> X.

Definition zero : nat :=
 fun (X : Type) (f : X -> X) (x : X) => x.
Definition one : nat :=
  fun (X : Type) (f : X -> X) (x : X) => f x.

Definition two : nat :=
  fun (X : Type) (f : X -> X) (x : X) => f (f x).

 Definition three : nat := @doit3times.

Definition succ (n : nat) : nat :=
  fun (X : Type) (f : X -> X) (x : X)  => f (n X f x).

Example succ_1 : succ zero = one.
Proof. reflexivity. Qed.
Example succ_2 : succ one = two.
Proof. reflexivity. Qed.
Example succ_3 : succ two = three.
Proof. reflexivity. Qed.

Definition plus (n m : nat) : nat :=
  fun (X : Type) (f: X -> X) (x : X) =>
      n X f (m X f x).

Example plus_1 : plus zero one = one.
Proof. reflexivity. Qed.
Example plus_2 : plus two three = plus three two.
Proof. reflexivity. Qed.
Example plus_3 :
  plus (plus two two) three = plus one (plus three three).
Proof. reflexivity. Qed.

Definition mult (n m : nat) : nat :=
  fun (X : Type) (f: X -> X) (x: X) =>
    m X (n X f) x.

Example mult_1 : mult one one = one.
Proof. reflexivity. Qed.
Example mult_2 : mult zero (plus three three) = zero.
Proof. reflexivity. Qed.
Example mult_3 : mult two three = plus three three.
Proof. reflexivity. Qed.

Definition exp (n m : nat) : nat :=
  fun (X : Type) (f: X -> X) (x : X) =>
      m (X -> X) (n X) f x.

Example exp_1 : exp two two = plus two two.
Proof. reflexivity. Qed.
Example exp_2 : exp three two = plus (mult two (mult two two)) one.
Proof. reflexivity. Qed.
Example exp_3 : exp three zero = one.
Proof. reflexivity. Qed.

End Church.
(** [] *)

End Exercises.
-------------------------------------------------
Require Export Poly.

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


