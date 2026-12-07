(import (rnrs)
        (srfi :64)
        (ychr runtime)
        (ychr pretty))

(define (fresh-session) (%make-session 0))

(test-begin "runtime")

;;; --------------------------------------------------------------------------
;;; %unify success cases
;;; --------------------------------------------------------------------------

(test-group "%unify success"
  (test-assert "atom = atom"
               (%unify (fresh-session) 'a 'a))
  (test-assert "int = int"
               (%unify (fresh-session) 1 1))
  (let* ((s (fresh-session))
         (x (make-var s)))
    (test-assert "var = int" (%unify s x 1))))

;;; --------------------------------------------------------------------------
;;; %unify failure raises a runtime error
;;; --------------------------------------------------------------------------

(test-group "%unify failure raises"
  (test-error "int mismatch" #t
              (%unify (fresh-session) 1 2))
  (test-error "atom mismatch" #t
              (%unify (fresh-session) 'foo 'bar))
  (test-error "list length mismatch" #t
              (let* ((s (fresh-session))
                     (x (make-var s))
                     (y (make-var s))
                     (lhs (%cons x (%cons y (%nil))))
                     (rhs (%cons 1 (%cons 2 (%cons 3 (%nil))))))
                (%unify s lhs rhs))))

;;; --------------------------------------------------------------------------
;;; Strict primitives classify their failures
;;;
;;; A rule guard is compiled to `(guard (%c ((chr-inst? %c) #f)) ...)`, so a
;;; primitive that fails because an argument is still unbound must raise a
;;; condition satisfying `chr-inst?` — that is what makes the rule delay and
;;; be retried after reactivation instead of aborting the query. A primitive
;;; that fails on a *bound* argument of the wrong type is a definite mistake
;;; and must not carry the marker, so it stays fatal inside a guard too.
;;;
;;; This mirrors `argError` in src/YCHR/Internal/Runtime/Registry.hs. See
;;; §"Soft guard failure" in docs/reference/language.md.
;;; --------------------------------------------------------------------------

;;; Run `thunk` and report how it failed: 'inst, 'general, or 'no-error.
(define (failure-kind thunk)
  (guard (c ((chr-inst? c) 'inst)
            (#t 'general))
    (thunk)
    'no-error))

(define (fresh-var) (make-var (fresh-session)))

;;; Each entry is (name unbound-call bound-wrong-type-call).
(define strict-primitives
  (list
   (list "+"              (lambda () (%add (fresh-var) 1))
                          (lambda () (%add 'a 1)))
   (list "-"              (lambda () (%sub 1 (fresh-var)))
                          (lambda () (%sub 1 'a)))
   (list "*"              (lambda () (%mul (fresh-var) 2))
                          (lambda () (%mul "x" 2)))
   (list "/"              (lambda () (%fdiv (fresh-var) 2))
                          (lambda () (%fdiv 'a 2)))
   (list "div"            (lambda () (%idiv (fresh-var) 2))
                          (lambda () (%idiv 'a 2)))
   (list "mod"            (lambda () (%imod 1 (fresh-var)))
                          (lambda () (%imod 1 'a)))
   (list "rem"            (lambda () (%irem (fresh-var) 2))
                          (lambda () (%irem "x" 2)))
   (list "<"              (lambda () (%lt (fresh-var) 1))
                          (lambda () (%lt 'a 1)))
   (list ">"              (lambda () (%gt (fresh-var) 1))
                          (lambda () (%gt "x" 1)))
   (list "=<"             (lambda () (%le 1 (fresh-var)))
                          (lambda () (%le 1 'a)))
   (list ">="             (lambda () (%ge 1 (fresh-var)))
                          (lambda () (%ge 1 'a)))
   (list "int_to_float"   (lambda () (%int-to-float (fresh-var)))
                          (lambda () (%int-to-float 'a)))
   (list "float_to_int"   (lambda () (%float-to-int (fresh-var)))
                          (lambda () (%float-to-int 'a)))
   (list "string_concat"  (lambda () (%str-concat (fresh-var) "b"))
                          (lambda () (%str-concat 1 "b")))
   (list "string_length"  (lambda () (%str-length (fresh-var)))
                          (lambda () (%str-length 1)))
   (list "string_split"   (lambda () (%str-split (fresh-var) ","))
                          (lambda () (%str-split 1 ",")))
   (list "string_to_int"  (lambda () (%str-to-int (fresh-var)))
                          (lambda () (%str-to-int 1)))
   (list "string_to_float" (lambda () (%str-to-float (fresh-var)))
                           (lambda () (%str-to-float 1)))
   (list "string_upper"   (lambda () (%str-upper (fresh-var)))
                          (lambda () (%str-upper 1)))
   (list "string_lower"   (lambda () (%str-lower (fresh-var)))
                          (lambda () (%str-lower 1)))
   (list "write"          (lambda () (%write (fresh-var)))
                          (lambda () (%write 1)))
   (list "writeln"        (lambda () (%writeln (fresh-var)))
                          (lambda () (%writeln 1)))
   (list "panic"          (lambda () (%panic (fresh-var)))
                          (lambda () (%panic 1)))
   (list "compound_to_list"
                          (lambda () (%compound-to-list (fresh-var)))
                          (lambda () (%compound-to-list 1)))
   (list "list_to_compound"
                          (lambda () (%list-to-compound (fresh-var)))
                          (lambda () (%list-to-compound 1)))
   (list "name_base"      (lambda () (%name-base (fresh-var)))
                          (lambda () (%name-base 1)))))

(test-group "unbound argument is an instantiation failure"
  (for-each
   (lambda (entry)
     (test-equal (car entry) 'inst (failure-kind (cadr entry))))
   strict-primitives))

(test-group "bound wrong-typed argument is a general failure"
  (for-each
   (lambda (entry)
     (when (caddr entry)
       (test-equal (car entry) 'general (failure-kind (caddr entry)))))
   strict-primitives))

;;; `panic/1` with a string is the error it exists to raise.
(test-equal "panic with a message is a general failure"
  'general (failure-kind (lambda () (%panic "boom"))))

;;; language.md §Soft guard failure: "When a call is both
;;; under-instantiated and ill-typed ... the instantiation diagnosis
;;; wins." In a guard that means the rule delays; once the variable is
;;; bound, the type error surfaces as a hard general failure.
(test-group "instantiation outranks a type error"
  (test-equal "unbound + ill-typed" 'inst
              (failure-kind (lambda () (%add (fresh-var) "foo"))))
  (test-equal "same call once bound" 'general
              (failure-kind (lambda () (%add 1 "foo")))))

;;; Division by zero is a definite mistake, not a missing binding, so it
;;; must abort a guard rather than delay it.
(test-group "division by zero stays a general failure"
  (test-equal "div" 'general (failure-kind (lambda () (%idiv 1 0))))
  (test-equal "mod" 'general (failure-kind (lambda () (%imod 1 0))))
  (test-equal "rem" 'general (failure-kind (lambda () (%irem 1 0)))))

;;; `%intdiv2` tests numeric-ness *before* division by zero on purpose:
;;; `zero?` on a variable record raises an untagged wrong-type
;;; condition, which would abort a guard that should have delayed.
;;; Swapping the two `cond` clauses turns these from 'inst to 'general.
(test-group "unbound divisor outranks division by zero"
  (test-equal "div" 'inst (failure-kind (lambda () (%idiv (fresh-var) 0))))
  (test-equal "mod" 'inst (failure-kind (lambda () (%imod (fresh-var) 0))))
  (test-equal "rem" 'inst (failure-kind (lambda () (%irem (fresh-var) 0)))))

;;; The other half of the language.md table: primitives that are total
;;; on unbound values must answer normally and never raise. Wrapping
;;; one of these by mistake would turn a working guard into one that
;;; silently delays for ever.
(test-group "total primitives never raise on an unbound argument"
  (test-equal "==" #f (equal?/chr (fresh-var) 1))
  (test-assert "unifiable" (%unifiable? (fresh-var) 1))
  (test-equal "ground" #f (%ground? (fresh-var)))
  (test-assert "var" (var? (fresh-var)))
  (test-equal "nonvar" #f (%nonvar? (fresh-var)))
  (test-equal "integer" #f (integer? (fresh-var)))
  (test-equal "string" #f (string? (fresh-var)))
  (let* ((s (fresh-session))
         (x (make-var s)))
    (test-assert "term_variables" (eq? x (get-arg (%term-variables x) 0)))
    (test-assert "copy_term" (var? (%copy-term s x)))))

;;; The happy paths must be untouched by the classification wrappers.
(test-group "strict primitives still compute"
  (test-equal "+" 3 (%add 1 2))
  (test-equal "-" 1 (%sub 3 2))
  (test-equal "*" 6 (%mul 2 3))
  (test-equal "/" 2.5 (%fdiv 5.0 2.0))
  (test-equal "div rounds toward negative infinity" -7 (%idiv 20 -3))
  (test-equal "mod takes the divisor's sign" -1 (%imod 20 -3))
  (test-equal "rem takes the dividend's sign" 2 (%irem 20 -3))
  (test-assert "< on ints" (%lt 1 2))
  (test-assert "< on strings" (%lt "a" "b"))
  (test-assert ">= on floats" (%ge 2.5 2.5))
  (test-equal "int_to_float" 1.0 (%int-to-float 1))
  (test-equal "float_to_int truncates toward zero" -1 (%float-to-int -1.7))
  (test-equal "string_concat" "ab" (%str-concat "a" "b"))
  (test-equal "string_length" 3 (%str-length "abc"))
  (test-equal "string_upper" "AB" (%str-upper "ab"))
  (test-equal "string_lower" "ab" (%str-lower "AB")))

;;; `string_split` splits on every occurrence of the separator and keeps
;;; the empty pieces, like `T.splitOn` does on the interpreter; the
;;; `strings/split_*` golden cases pin the same answers there.
(test-group "%str-split"
  (test-equal "basic" (list "foo" "bar" "baz")
              (%str-split "foo,bar,baz" ","))
  (test-equal "no separator" (list "abc") (%str-split "abc" ","))
  (test-equal "empty input" (list "") (%str-split "" ","))
  (test-equal "adjacent separators" (list "a" "" "b") (%str-split "a,,b" ","))
  (test-equal "leading" (list "" "a") (%str-split ",a" ","))
  (test-equal "trailing" (list "a" "") (%str-split "a," ","))
  (test-equal "multi-char separator" (list "a" "b" "c")
              (%str-split "a::b::c" "::"))
  (test-equal "separator is the whole string" (list "" "")
              (%str-split "abc" "abc"))
  ;; Non-ASCII, where a byte-indexed implementation would go wrong.
  (test-equal "unicode pieces" (list "café" "ok") (%str-split "café::ok" "::"))
  (test-equal "unicode separator" (list "a" "b") (%str-split "a→b" "→"))
  (test-equal "empty separator is a general failure" 'general
              (failure-kind (lambda () (%str-split "abc" "")))))

;;; Number parsing. The accepted text is a literal's shape and nothing
;;; else, like `stringToInt`/`stringToFloat` on the interpreter; the
;;; `string_to_number/` golden cases pin the same answers there.
(test-group "%str-to-int / %str-to-float"
  (test-equal "zero" 0 (%str-to-int "0"))
  (test-equal "positive" 42 (%str-to-int "42"))
  (test-equal "negative" -7 (%str-to-int "-7"))
  (test-equal "leading zeros" 7 (%str-to-int "007"))
  ;; Beyond the fixnum range, so this pins bignums on both backends.
  (test-equal "big" 123456789012345678901234567890
              (%str-to-int "123456789012345678901234567890"))
  (test-equal "float" 3.7 (%str-to-float "3.7"))
  (test-equal "negative float" -3.7 (%str-to-float "-3.7"))
  (test-equal "whole float keeps its type" 5.0 (%str-to-float "5.0"))
  ;; `equal?` cannot tell -0.0 from 0.0, so pin the printed sign, which
  ;; is what the `f_neg_zero` golden case pins on the interpreter.
  (test-assert "negative zero keeps its sign"
               (string=? (number->string (%str-to-float "-0.0")) "-0.0"))
  (test-equal "trailing zeros" 1.5 (%str-to-float "1.500"))
  ;; Everything else is a general failure, never a wrong answer.
  (for-each
   (lambda (bad)
     (test-equal (string-append "not an int: " bad) 'general
                 (failure-kind (lambda () (%str-to-int bad)))))
   (list "" " " "abc" "3.7" "+1" "1 " " 1" "1e5" "-" "--1" "0x10"
         "1,000" "1/2" "inf.0" "café" "١٢٣"))
  (for-each
   (lambda (bad)
     (test-equal (string-append "not a float: " bad) 'general
                 (failure-kind (lambda () (%str-to-float bad)))))
   (list "" " " "abc" "42" "+1.5" "1.5 " " 1.5" "1e5" "1." ".5" "-" "1.2.3"
         "-.5" "#x1.8" "nan.0" "١.٥"))
  ;; The messages, not just the kinds: the interpreter's golden `.error`
  ;; cases pin the same text. `error-message` below would do, but it is
  ;; defined further down the file.
  (test-equal "not a number names the call and the text"
              "string_to_int: \"abc\" is not a number"
              (guard (c ((error? c) (condition-message c)))
                (%str-to-int "abc")))
  (test-equal "a float is not an int" "string_to_int: \"3.7\" is not a number"
              (guard (c ((error? c) (condition-message c)))
                (%str-to-int "3.7")))
  (test-equal "an int is not a float" "string_to_float: \"42\" is not a number"
              (guard (c ((error? c) (condition-message c)))
                (%str-to-float "42")))
  (test-equal "a non-string is a type error"
              "string_to_int: expected 1 Text argument"
              (guard (c ((error? c) (condition-message c)))
                (%str-to-int 1))))

;;; library(files). The scratch file lives next to the tests, which run
;;; from scheme/test, and is removed at the end.
(define (write-bytes p bytes)
  (call-with-port (open-file-output-port p (file-options no-fail))
    (lambda (port) (put-bytevector port (u8-list->bytevector bytes)))))
(define (string-contains? s needle)
  (and (string? s)
       (let ((n (string-length s)) (m (string-length needle)))
         (let loop ((i 0))
           (cond ((> (+ i m) n) #f)
                 ((string=? (substring s i (+ i m)) needle) #t)
                 (else (loop (+ i 1))))))))
(define (file-error-message thunk)
  (guard (c ((message-condition? c) (condition-message c))) (thunk) #f))
(test-group "%read-file / %write-file"
  (let ((p "files-test.tmp"))
    (dynamic-wind
      (lambda () #f)
      (lambda ()
        (test-equal "write returns unit" (string->symbol "()")
                    (%write-file p "old, longer"))
        (%write-file p "h\xe9;llo\nw\xf6;rld\n")
        (test-equal "round trip, truncated" "h\xe9;llo\nw\xf6;rld\n"
                    (%read-file p))
        (%write-file p "")
        (test-equal "empty file" "" (%read-file p))
        (write-bytes p '(#xEF #xBB #xBF #x78))
        (test-equal "BOM is kept" (string #\xFEFF #\x) (%read-file p))
        (write-bytes p '(#xEF #xBB #xBF #xEF #xBB #xBF))
        (test-equal "two BOMs are kept" (string #\xFEFF #\xFEFF) (%read-file p))
        (write-bytes p '(#x61 #x0D #x0A))
        (test-equal "CRLF is kept" (string #\a #\return #\newline) (%read-file p))
        (write-bytes p '(#x61 #xFF))
        (test-assert "bad UTF-8"
                     (string-contains? (file-error-message (lambda () (%read-file p)))
                                       "files-test.tmp: Not valid UTF-8")))
      (lambda () (when (file-exists? p) (delete-file p)))))
  (test-assert "missing file"
               (string-contains?
                (file-error-message (lambda () (%read-file "no-such-dir/x.txt")))
                "read_file: no-such-dir/x.txt: No such file or directory"))
  (test-assert "write into missing dir"
               (string-contains?
                (file-error-message (lambda () (%write-file "no-such-dir/x.txt" "a")))
                "write_file: no-such-dir/x.txt: No such file or directory"))
  (test-assert "directory is a runtime error"
               (string-contains? (file-error-message (lambda () (%read-file ".")))
                                 "read_file: .: "))
  (test-error "non-string path" #t (%read-file 1))
  (test-error "non-string contents" #t (%write-file "x.tmp" 1)))

;;; `listToCompound` in the Haskell registry rejects an improper tail, an
;;; empty list and a non-atom head. Checking only the length would let
;;; `[f, x | T]` quietly build `f(x)` and `[1, 2]` build a term whose
;;; functor is a number. Every rejection is diagnosed against the
;;; top-level argument, so a bound list with an unbound tail is a
;;; *general* failure — `argError` sees the list, and the list is bound.
(test-group "%list-to-compound rejections"
  (test-equal "well-formed" 'f
              (term-functor (%list-to-compound
                             (%cons 'f (%cons 1 (%nil))))))
  (test-equal "improper tail" 'general
              (failure-kind (lambda ()
                              (%list-to-compound
                               (%cons 'f (%cons 1 (fresh-var)))))))
  (test-equal "non-atom head" 'general
              (failure-kind (lambda ()
                              (%list-to-compound
                               (%cons 1 (%cons 2 (%nil)))))))
  (test-equal "empty list" 'general
              (failure-kind (lambda () (%list-to-compound (%nil)))))
  (test-equal "unbound argument" 'inst
              (failure-kind (lambda () (%list-to-compound (fresh-var))))))

;;; --------------------------------------------------------------------------
;;; %bool-from-value — the `bfrom-val` bridge
;;;
;;; Scheme truthiness must not decide a guard: an unbound variable is a
;;; record, hence truthy, and would read as *true* rather than as "cannot
;;; be decided yet". Mirrors `boolFromValue` in the Haskell interpreter.
;;; --------------------------------------------------------------------------

(test-group "%bool-from-value"
  (test-assert "true passes through" (%bool-from-value #t))
  (test-equal "false passes through" #f (%bool-from-value #f))
  (test-equal "unbound variable is an instantiation failure"
              'inst
              (failure-kind (lambda () (%bool-from-value (fresh-var)))))
  (test-equal "bound non-boolean is a general failure"
              'general
              (failure-kind (lambda () (%bool-from-value 5))))
  (let* ((s (fresh-session))
         (x (make-var s)))
    (%unify s x #t)
    (test-assert "derefs through a binding" (%bool-from-value x))))

;;; --------------------------------------------------------------------------
;;; %apply-closure — the `'$call'` dispatch construct
;;;
;;; Mirrors `applyClosure` in the Haskell interpreter. A closure resolves
;;; through the session's callables table by (functor, identity, declared
;;; arity); a function reference is looked up at the arity it records, a
;;; lifted lambda at the arity it is applied at, captured values are
;;; passed before the application arguments, an unbound closure is an
;;; instantiation failure, and everything else is a definite mismatch.
;;;
;;; The identities are built with `string->symbol` because a flattened
;;; function name contains `:`, which R6RS does not admit as a subsequent
;;; identifier character even though Guile reads it.
;;; --------------------------------------------------------------------------

(define prelude-double (string->symbol "prelude:double"))
(define prelude-nope (string->symbol "prelude:nope"))

;; A session with three callables registered: a function reference at
;; two arities (so a key of functor and identity alone would resolve the
;; unary reference to the binary procedure — the declared-arity check is
;; what stops it) and a unary lifted lambda carrying one capture.
(define (closure-session)
  (let ((s (fresh-session)))
    (register-callable! s '/ prelude-double 1 (lambda (s a) (* 2 a)))
    (register-callable! s '/ prelude-double 2 (lambda (s a b) (+ a b)))
    (register-callable! s '__closure 'm__lambda_0 1 (lambda (s cap a) (+ cap a)))
    s))

;; The closure value a `fun name/arity` reference produces.
(define (funref-closure identity arity)
  (make-term '/ (vector identity arity)))

;;; --------------------------------------------------------------------------
;;; `deep-eval-value` dispatch for `host:` terms
;;;
;;; A `host:` call in data position keeps the vmName `host__F` as its
;;; functor, while `*prelude-host-calls*` is keyed by the bare name `F`.
;;; The walker decodes the functor before the host-call fallback,
;;; mirroring the Haskell interpreter's `callByKey`. Pinned here because
;;; the golden harness runs positive cases only, and because the
;;; arity-mismatch handling differs between the backends (see
;;; dev-docs/SCHEME_BACKEND_GAPS.md).
;;;
;;; A (functor, arity) no table answers is data: the walker rebuilds the
;;; compound with its arguments walked instead of reporting it, so a
;;; constructor term reached through a variable is a value, like the
;;; same term written inline.
;;; --------------------------------------------------------------------------

;; The message carried by the runtime error `thunk` raises, or #f when
;; it returns normally.
(define (error-message thunk)
  (guard (c ((error? c) (condition-message c)))
    (thunk)
    #f))

;; The unit atom both `%write` and `%writeln` return, Haskell's
;; `VAtom "()"`.
(define unit-atom (string->symbol "()"))

;; Capture everything `thunk` writes to (current-output-port) and
;; return it as a string. The only way to assert a printed form.
(define (capture-stdout thunk)
  (cdr (capture-stdout+value thunk)))

;; Capture both the value `thunk` returns and what it printed, as
;; (value . text). Used where a call both prints and yields a value.
(define (capture-stdout+value thunk)
  (let-values (((port extract) (open-string-output-port)))
    (let ((v (parameterize ((current-output-port port)) (thunk))))
      (cons v (extract)))))

(test-group "host functor deep-eval"
  (test-equal "host__+/2 evaluates"
              2
              (deep-eval-value (fresh-session)
                               (make-term 'host__+ (vector 1 1))))
  (test-equal "a nested host call evaluates"
              7
              (deep-eval-value (fresh-session)
                               (make-term 'host__+
                                          (vector (make-term 'host__*
                                                             (vector 2 3))
                                                  1))))
  ;; Arity is part of the prelude key, so the unary shape misses even
  ;; though `-` is registered at arity 2. The shape is data here;
  ;; Haskell reaches the binary primitive instead and reports its arity
  ;; error (the recorded divergence).
  (test-equal "an arity no primitive provides stays data"
              'host__-
              (term-functor
               (deep-eval-value (fresh-session)
                                (make-term 'host__- (vector 3)))))
  ;; A functor no table answers is data, kept under its own functor — no
  ;; decoding, no diagnostic.
  (test-equal "an unmatched mangled functor is kept as written"
              'm__pair
              (term-functor
               (deep-eval-value (fresh-session)
                                (make-term 'm__pair (vector 1 2)))))
  (test-equal "an undeclared functor is kept as written"
              "pair(1, 2)"
              (pretty-term
               (deep-eval-value (fresh-session)
                                (make-term 'pair (vector 1 2)))))
  ;; The raw-functor tier: a bare host name that the compiler never
  ;; canonicalized (a `quote`d atom, say) is answered directly.
  (test-equal "a bare host name evaluates"
              1
              (deep-eval-value (fresh-session)
                               (make-term 'copy_term (vector 1))))
  (test-equal "host__name_base evaluates"
              'foo
              (deep-eval-value (fresh-session)
                               (make-term 'host__name_base
                                          (vector 'm__foo))))
  ;; Arity is part of the prelude key, so the wrong arity misses the
  ;; table and the shape stays data. Haskell's name-only registry
  ;; reaches the primitive and reports *its* arity error instead — the
  ;; same divergence as `host:'-'(3)`, recorded in
  ;; dev-docs/SCHEME_BACKEND_GAPS.md.
  (test-equal "a bare host name at a wrong arity stays data"
              'copy_term
              (term-functor
               (deep-eval-value (fresh-session)
                                (make-term 'copy_term (vector 1 2)))))
  ;; The `host:` shape is matched on the raw vmName `host__F`, never on
  ;; a decoded `host:` prefix, so an unqualified atom is not promoted
  ;; to a host call by spelling alone: `host__no_such` starts with the
  ;; `host__` text but carries no module split, and decodes to the
  ;; unqualified `host:no_such`. Nothing answers it, so it is data.
  (test-equal "an unqualified host-looking name is data"
              'host__no_such
              (term-functor
               (deep-eval-value (fresh-session)
                                (make-term 'host__no_such (vector "x")))))
  ;; `write`/`writeln` print and then yield the unit atom, as the
  ;; Haskell registry's `writeStr`/`writeStrLn` do.
  (test-equal "host__write prints and returns unit"
              unit-atom
              (deep-eval-value (fresh-session)
                               (make-term 'host__write (vector "x"))))
  (test-equal "host__writeln prints and returns unit"
              unit-atom
              (deep-eval-value (fresh-session)
                               (make-term 'host__writeln (vector "x"))))
  ;; `print` lives in Haskell's `metaHostCallRegistry`, which the
  ;; composed `defaultHostCallRegistry` includes, so `is` reaches it;
  ;; the Scheme table registered it at arity 1. Pinned as (value .
  ;; stdout) so the printed form is checked too.
  (test-equal "host__print deep-evaluates to unit"
              (cons unit-atom "1\n")
              (capture-stdout+value
               (lambda ()
                 (deep-eval-value (fresh-session)
                                  (make-term 'host__print (vector 1))))))
  ;; The raw-functor tier answers a bare `print` atom too.
  (test-equal "a bare print name deep-evaluates to unit"
              (cons unit-atom "1\n")
              (capture-stdout+value
               (lambda ()
                 (deep-eval-value (fresh-session)
                                  (make-term 'print (vector 1))))))
  ;; `read_term_from_string` lives in Haskell's `metaHostCallRegistry`,
  ;; which the composed `defaultHostCallRegistry` includes, so `is`
  ;; reaches it; the Scheme table registered it at arity 1. Its result is
  ;; a term that pretty-prints in surface syntax.
  (test-equal "host__read_term_from_string deep-evaluates a term"
              "f(1, hello)"
              (pretty-term
               (deep-eval-value (fresh-session)
                                (make-term 'host__read_term_from_string
                                           (vector "f(1, hello)")))))
  ;; The raw-functor tier answers a bare `read_term_from_string` atom too.
  (test-equal "a bare read_term_from_string name deep-evaluates"
              'hello
              (deep-eval-value (fresh-session)
                               (make-term 'read_term_from_string
                                          (vector "hello"))))
  ;; Arity is part of the prelude key, so the binary shape misses the
  ;; table and is data.
  (test-equal "read_term_from_string at a wrong arity stays data"
              'host__read_term_from_string
              (term-functor
               (deep-eval-value (fresh-session)
                                (make-term 'host__read_term_from_string
                                           (vector "f(1)" "g(2)")))))
  ;; `write_term_to_string` lives in the same registry and joined the
  ;; table at arity 1, so the `host:` term form reaches it too.
  (test-equal "host__write_term_to_string deep-evaluates a term"
              "f(1, hello)"
              (deep-eval-value (fresh-session)
                               (make-term 'host__write_term_to_string
                                          (vector (make-term 'f (vector 1 'hello))))))
  (test-equal "a bare write_term_to_string name deep-evaluates"
              "1"
              (deep-eval-value (fresh-session)
                               (make-term 'write_term_to_string (vector 1))))
  (test-equal "write_term_to_string at a wrong arity stays data"
              'host__write_term_to_string
              (term-functor
               (deep-eval-value (fresh-session)
                                (make-term 'host__write_term_to_string
                                           (vector 1 2))))))

;;; --------------------------------------------------------------------------
;;; `%print`: the runtime's `print` host call
;;;
;;; Mirrors `print` in `YCHR.Internal.Meta`: each argument is rendered
;;; with the surface pretty-printer (`prettyTerm` on the Haskell side)
;;; on its own line, and the unit atom is returned. Pinned here because
;;; `print` writes to stdout, which the golden harness compares on the
;;; Scheme side but ignores on the Haskell side, so no shared
;;; `.expected` can capture it.
;;; --------------------------------------------------------------------------

(test-group "%print pretty-prints and returns unit"
  (test-equal "compound with an unbound variable"
              "pair(1, _)\n"
              (capture-stdout
               (lambda ()
                 (%print (make-term 'pair (vector 1 (fresh-var)))))))
  (test-equal "string is quoted"
              "\"hi\"\n"
              (capture-stdout (lambda () (%print "hi"))))
  (test-equal "list uses surface syntax"
              "[1, 2]\n"
              (capture-stdout
               (lambda () (%print (%cons 1 (%cons 2 (%nil)))))))
  (test-equal "atom stays bare"
              "foo\n"
              (capture-stdout (lambda () (%print 'foo))))
  ;; Negative integers are parenthesized and booleans become
  ;; `true`/`false`; both differ from `display`, so these two bite if
  ;; `%print` ever regresses to a raw `display`.
  (test-equal "negative integer is parenthesized"
              "(-3)\n"
              (capture-stdout (lambda () (%print -3))))
  (test-equal "boolean uses surface spelling"
              "true\n"
              (capture-stdout (lambda () (%print #t))))
  (test-equal "one line per argument"
              "1\n\"hi\"\n"
              (capture-stdout (lambda () (%print 1 "hi"))))
  (test-equal "no arguments prints nothing and returns unit"
              (cons unit-atom "")
              (capture-stdout+value (lambda () (%print))))
  (test-equal "returns the unit atom"
              (cons unit-atom "42\n")
              (capture-stdout+value (lambda () (%print 42)))))

;;; --------------------------------------------------------------------------
;;; `pretty-term` quotes atoms like Haskell's `renderAtom`
;;;
;;; `prettyTerm` renders an atom through `renderAtom`/`needsQuoting`
;;; (YCHR.Internal.Pretty / YCHR.Internal.PExpr): only a bare lowercase
;;; identifier of letters, digits and underscores stays bare, and the
;;; module and base halves of a qualified name are quoted independently.
;;; Locked here against the printer itself so a regression is local, and
;;; because `a²`/`aⅧ` (categories No/Nl) would silently become quoted
;;; under a narrower `char-alphabetic?`/`char-numeric?` port.
;;; --------------------------------------------------------------------------

(test-group "pretty-term quotes atoms like renderAtom"
  (test-equal "bare lowercase atom"
              "foo"
              (pretty-term 'foo))
  (test-equal "underscore stays bare"
              "foo_bar"
              (pretty-term 'foo_bar))
  (test-equal "the unit atom is quoted"
              "'()'"
              (pretty-term unit-atom))
  (test-equal "a space is quoted"
              "'hello world'"
              (pretty-term (string->symbol "hello world")))
  (test-equal "a word operator is quoted"
              "'is'"
              (pretty-term 'is))
  (test-equal "an uppercase lead is quoted"
              "'Abc'"
              (pretty-term (string->symbol "Abc")))
  (test-equal "an embedded quote is doubled"
              "'a''b'"
              (pretty-term (string->symbol "a'b")))
  ;; The reader decodes `\\`, `\n` and `\t` inside a quoted atom, so the
  ;; printer has to escape them or its output would not re-read as the
  ;; same name (`'\=='` decodes to `==`).
  (test-equal "an embedded backslash is escaped"
              "'\\\\=='"
              (pretty-term (string->symbol "\\==")))
  (test-equal "a newline and tab are escaped"
              "'a\\nb\\tc'"
              (pretty-term (string->symbol "a\nb\tc")))
  ;; Nl/No categories are isAlphaNum in Haskell: they must stay bare,
  ;; which is why the predicate uses `char-general-category`.
  (test-equal "an No character stays bare"
              "a²"
              (pretty-term (string->symbol "a²")))
  (test-equal "an Nl character stays bare"
              "aⅧ"
              (pretty-term (string->symbol "aⅧ")))
  ;; Lt (titlecase) is isAlpha but not isLower: quoted as a lead,
  ;; allowed in the tail.
  (test-equal "a titlecase lead is quoted"
              "'ǅabc'"
              (pretty-term (string->symbol "ǅabc")))
  (test-equal "a titlecase tail character stays bare"
              "aǅb"
              (pretty-term (string->symbol "aǅb")))
  (test-equal "qualified halves are quoted independently"
              "mymodule:'£foo'"
              (pretty-term (string->symbol "mymodule__%%u0000a3foo")))
  (test-equal "qualified bare halves stay bare"
              "mymodule:uaafoo"
              (pretty-term (string->symbol "mymodule__uaafoo"))))

;;; --------------------------------------------------------------------------
;;; `pretty-term` renders operators like `prettyTerm`
;;;
;;; A port of `prettyPrec` in `YCHR.Internal.PExpr` driven by
;;; `Pretty.prettyOps`: infix, prefix and postfix forms with the
;;; precedence-based parenthesization, the `:`/`,`/`;` spacing rules,
;;; the `fun(...) -> ... end` lambda form, and list elements at argument
;;; precedence. Operators are spelled through `string->symbol` where the
;;; reader would otherwise treat them as Scheme syntax (`,`, `;`).
;;; --------------------------------------------------------------------------

(test-group "pretty-term renders operators like prettyTerm"
  (test-equal "infix"
              "1 + 1"
              (pretty-term (make-term '+ (vector 1 1))))
  ;; `*` (400) binds tighter than `+` (500): the nested one is
  ;; parenthesized only on the side that needs it.
  (test-equal "tighter operator as an argument stays bare"
              "1 * 2 + 3"
              (pretty-term (make-term '+ (vector (make-term '* (vector 1 2)) 3))))
  (test-equal "looser operator as an argument is parenthesized"
              "1 * (2 + 3)"
              (pretty-term (make-term '* (vector 1 (make-term '+ (vector 2 3))))))
  ;; `=` is xfx, so its right operand at equal fixity needs parentheses.
  (test-equal "an xfx operator does not chain without parentheses"
              "a = (b = c)"
              (pretty-term (make-term '= (vector 'a (make-term '= (vector 'b 'c))))))
  ;; `-` is `fy 200` (prefix) as well as `yfx 500` (infix); arity picks
  ;; the form, exactly as the parser's table does.
  (test-equal "a prefix operator" "- x" (pretty-term (make-term '- (vector 'x))))
  (test-equal "a left-associative chain"
              "1 + 2 + 3"
              (pretty-term (make-term '+
                                      (vector (make-term '+ (vector 1 2)) 3))))
  ;; `,` and `;` close up on the left, `:` on both sides.
  (test-equal "comma spacing"
              "a, b"
              (pretty-term (make-term (string->symbol ",") (vector 'a 'b))))
  (test-equal "semicolon spacing"
              "a; b"
              (pretty-term (make-term (string->symbol ";") (vector 'a 'b))))
  (test-equal "colon spacing"
              "m:f"
              (pretty-term (make-term (string->symbol ":") (vector 'm 'f))))
  ;; A qualified operator is the `:` compound, so its argument is
  ;; parenthesized against the `:` fixity.
  (test-equal "a mangled qualified operator"
              "prelude:(1 + 1)"
              (pretty-term (make-term (string->symbol "prelude__+") (vector 1 1))))
  (test-equal "a mangled qualified functor"
              "m:f(1)"
              (pretty-term (make-term (string->symbol "m__f") (vector 1))))
  ;; List elements are rendered at argument precedence, so a comma
  ;; operator inside a list is parenthesized.
  (test-equal "a comma compound inside a list"
              "[(a, b)]"
              (pretty-term
               (%cons (make-term (string->symbol ",") (vector 'a 'b)) (%nil))))
  ;; A lambda keeps its `end` delimiter; its variables are unbound, so
  ;; they render as `_` (the Scheme runtime has no variable aliases).
  (test-equal "a lambda term"
              "fun(_, _) -> _ end"
              (pretty-term (%read-term-from-string (fresh-session)
                                                  "fun(X, Y) -> X end")))
  ;; A 0-arity compound is the atom of its name, as `runtimeToPExpr`
  ;; maps a 0-arity `CompoundTerm` to `PE.Atom`.
  (test-equal "a 0-arity term is an atom"
              "f"
              (pretty-term (make-term 'f (vector)))))

;;; --------------------------------------------------------------------------
;;; print_store and write_store_to_list
;;;
;;; The two meta primitives that expose the store, ports of
;;; `YCHR.Internal.Meta`'s `print_store` and `write_store_to_list` on top
;;; of `getAllStoredConstraints`: every *alive* constraint, grouped by
;;; constraint type in ascending index order and, within a type, in store
;;; order. A hand-built session carries the type names as
;;; `%make-session`'s fourth argument, in the compiler's mangled `vmName`
;;; form.
;;; --------------------------------------------------------------------------

;; A two-type session: type 0 is the qualified `m:c`, type 1 the
;; unqualified `d`.
(define (named-session)
  (%make-session 2 '() (make-op-table '()) (vector "m__c" "d")))

(test-group "print_store and write_store_to_list"
  ;; `m:c` with an unbound variable, a dead `m:c(1)` stored before it,
  ;; and `d(2, 3)` after it: the list is type-ordered, dead-free, and the
  ;; variable renders `_`.
  (define (seeded)
    (let* ((s (named-session))
           (x (make-var s)))
      (let ((dead (create-constraint s 0 (vector 1))))
        (store-constraint s dead)
        (kill-constraint s dead))
      (store-constraint s (create-constraint s 0 (vector x)))
      (store-constraint s (create-constraint s 1 (vector 2 3)))
      s))
  (test-equal "type-ordered, dead-free, qualified, deep-rendered"
              "[m:c(_), d(2, 3)]"
              (pretty-term (%write-store-to-list (seeded))))
  (test-equal "print_store prints the same lines and returns the unit atom"
              (cons unit-atom "m:c(_)\nd(2, 3)\n")
              (capture-stdout+value (lambda () (%print-store (seeded)))))
  (test-equal "an empty store is the empty list"
              "[]"
              (pretty-term (%write-store-to-list (fresh-session))))
  ;; The port of `deepDeref` walks the arguments recursively, so a bound
  ;; variable inside a compound argument is resolved.
  (test-equal "arguments are deep-dereferenced"
              "[d(f(7))]"
              (let* ((s (named-session))
                     (x (make-var s)))
                (%unify s x 7)
                (store-constraint
                 s (create-constraint s 1 (vector (make-term 'f (vector x)))))
                (pretty-term (%write-store-to-list s))))
  ;; A 0-arity constraint is a 0-arity compound, which the printer
  ;; renders as the bare atom, as `runtimeToPExpr` maps a 0-arity
  ;; `CompoundTerm` to `PE.Atom`.
  (test-equal "a 0-arity constraint prints as an atom"
              "[d]"
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 1 (vector)))
                (pretty-term (%write-store-to-list s))))
  ;; The qualified form goes through the same atom collapse on both
  ;; halves: the `:` compound's right operand is a 0-arity compound, so it
  ;; renders `m:c`, not `m:c()`.
  (test-equal "a 0-arity qualified constraint prints as a qualified atom"
              "[m:c]"
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 0 (vector)))
                (pretty-term (%write-store-to-list s))))
  ;; A session with no type names labels by index: the `c#type_N`
  ;; fallback `constraintTypeLabel` uses.
  (test-equal "an unnamed type falls back to c#type_N"
              "['c#type_0'(1)]"
              (let ((s (%make-session 1)))
                (store-constraint s (create-constraint s 0 (vector 1)))
                (pretty-term (%write-store-to-list s))))
  ;; `print_store` on an empty store prints nothing and still returns the
  ;; unit atom.
  (test-equal "print_store on an empty store prints nothing"
              (cons unit-atom "")
              (capture-stdout+value (lambda () (%print-store (fresh-session)))))
  ;; The traversal reads each type's storage snapshot, which the store
  ;; index does not change. Twenty constraints cross `index-threshold`
  ;; (16) and make the type indexed; a killed slot is still skipped and
  ;; the rest stay in store order.
  (test-equal "an indexed bucket lists in store order, dead slot skipped"
              (string-append
               "["
               (apply string-append
                      (map (lambda (i)
                             (string-append "d(" (number->string i) "), "))
                           '(0 1 2 3 4 5 6 8 9 10 11 12 13 14 15 16 17 18)))
               "d(19)]")
              (let ((s (%make-session 1 (list (cons 0 (list 0)))
                                     (make-op-table '()) (vector "d"))))
                (do ((i 0 (+ i 1))) ((= i 20))
                  (let ((susp (create-constraint s 0 (vector i))))
                    (store-constraint s susp)
                    (when (= i 7) (kill-constraint s susp))))
                (pretty-term (%write-store-to-list s))))
  ;; The mangled table's `%u` escapes and a base that itself contains a
  ;; `:` both survive the split: only `__` separates module from base.
  (test-equal "escaped and colon-bearing type names round-trip"
              "[esc:'a:b'(1), esc:héllo(2)]"
              (let ((s (%make-session 2 '() (make-op-table '())
                                     (vector "esc__a:b" "esc__h%%u0000e9llo"))))
                (store-constraint s (create-constraint s 0 (vector 1)))
                (store-constraint s (create-constraint s 1 (vector 2)))
                (pretty-term (%write-store-to-list s)))))

;;; --------------------------------------------------------------------------
;;; print_store / write_store_to_list with a filter term
;;;
;;; The one-argument forms list only the constraints the filter unifies
;;; with: the functor names the type, and the whole term is the pattern.
;;; Only the named types are visited, and a ground pattern argument goes
;;; through the store index when the type is indexed.
;;; --------------------------------------------------------------------------

(test-group "write_store_to_list with a filter"
  (test-equal "one type only"
              "[d(2, 3)]"
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 0 (vector 1)))
                (store-constraint s (create-constraint s 1 (vector 2 3)))
                (pretty-term
                 (%write-store-to-list
                  s (make-term 'd (vector (make-var s) (make-var s)))))))
  (test-equal "a qualified filter names its module, mangled like the table"
              "[m:c(_)]"
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 0 (vector (make-var s))))
                (store-constraint s (create-constraint s 1 (vector 2 3)))
                (pretty-term
                 (%write-store-to-list s (make-term 'm__c (vector (make-var s)))))))
  (test-equal "a ground argument narrows"
              "[d(2, 3), d(2, 4)]"
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 1 (vector 2 3)))
                (store-constraint s (create-constraint s 1 (vector 5 6)))
                (store-constraint s (create-constraint s 1 (vector 2 4)))
                (pretty-term
                 (%write-store-to-list
                  s (make-term 'd (vector 2 (make-var s)))))))
  ;; A repeated variable has to hold across the arguments, so this is one
  ;; unifiable check of the whole term and not one per argument.
  (test-equal "a repeated variable matches one term only"
              "[d(2, 2)]"
              (let* ((s (named-session))
                     (x (make-var s)))
                (store-constraint s (create-constraint s 1 (vector 2 2)))
                (store-constraint s (create-constraint s 1 (vector 2 3)))
                (pretty-term
                 (%write-store-to-list s (make-term 'd (vector x x))))))
  (test-equal "a nullary type is filtered by its atom"
              "[flag]"
              (let ((s (%make-session 1 '() (make-op-table '()) (vector "flag"))))
                (store-constraint s (create-constraint s 0 (vector)))
                (pretty-term (%write-store-to-list s 'flag))))
  (test-equal "no match is the empty list"
              "[]"
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 1 (vector 2 3)))
                (pretty-term (%write-store-to-list s (make-term 'd (vector 9 9))))))
  ;; A type below `index-threshold` is answered by its whole bucket; past
  ;; it the ground argument is a lookup, and the non-ground suspension
  ;; filed in the index's fallback set still matches.
  (test-equal "an indexed type answers a ground argument"
              "[d(7)]"
              (let ((s (%make-session 1 (list (cons 0 (list 0)))
                                     (make-op-table '()) (vector "d"))))
                (do ((i 0 (+ i 1))) ((= i 20))
                  (store-constraint s (create-constraint s 0 (vector i))))
                (pretty-term (%write-store-to-list s (make-term 'd (vector 7))))))
  (test-equal "a non-ground suspension stays a candidate"
              "[d(_), d(7)]"
              (let* ((s (%make-session 1 (list (cons 0 (list 0)))
                                       (make-op-table '()) (vector "d")))
                     (x (make-var s)))
                (store-constraint s (create-constraint s 0 (vector x)))
                (do ((i 0 (+ i 1))) ((= i 19))
                  (store-constraint s (create-constraint s 0 (vector (+ i 8)))))
                (store-constraint s (create-constraint s 0 (vector 7)))
                (pretty-term (%write-store-to-list s (make-term 'd (vector 7))))))
  ;; The type set is the store's, not the type-name table's: a session
  ;; that names no type still lists and filters, under `c#type_N`.
  (test-equal "a type the session does not name is still reachable"
              "['c#type_0'(1)]"
              (let ((s (%make-session 1)))
                (store-constraint s (create-constraint s 0 (vector 1)))
                (pretty-term
                 (%write-store-to-list
                  s
                  (make-term (string->symbol "c#type_0") (vector (make-var s)))))))
  ;; The functor is in the compiler's mangled alphabet, so its `%%u`
  ;; escape decodes on both sides: the filter names the type it spells.
  (test-equal "an escaped filter functor matches its type"
              "[esc:héllo(2)]"
              (let ((s (%make-session 1 '() (make-op-table '())
                                     (vector "esc__h%%u0000e9llo"))))
                (store-constraint s (create-constraint s 0 (vector 2)))
                (pretty-term
                 (%write-store-to-list
                  s
                  (make-term (string->symbol "h%%u0000e9llo")
                             (vector (make-var s)))))))
  ;; Only position 1 of d/2 is indexed here. Probing position 0 would
  ;; read an index the store never files, and lose every candidate.
  (test-equal "an unindexed position is skipped, the indexed one narrows"
              "[d(7, 8)]"
              (let ((s (%make-session 1 (list (cons 0 (list 1)))
                                     (make-op-table '()) (vector "d"))))
                (do ((i 0 (+ i 1))) ((= i 20))
                  (store-constraint s (create-constraint s 0 (vector i (+ i 1)))))
                (pretty-term (%write-store-to-list s (make-term 'd (vector 7 8))))))
  (test-error "an unknown type is an error" #t
              (%write-store-to-list (named-session) (make-term 'nope (vector))))
  (test-error "a second filter term is an error" #t
              (%write-store-to-list (named-session) 'a 'b)))

(test-group "print_store with a filter"
  (test-equal "prints only the matching lines, still returns the unit atom"
              (cons unit-atom "d(2, 3)\n")
              (let ((s (named-session)))
                (store-constraint s (create-constraint s 0 (vector 1)))
                (store-constraint s (create-constraint s 1 (vector 2 3)))
                (capture-stdout+value
                 (lambda ()
                   (%print-store
                    s (make-term 'd (vector (make-var s) (make-var s)))))))))

;;; --------------------------------------------------------------------------
;;; The search driver: `%solve`, `%findall`, `%fold-solutions`, `%fail`,
;;; `%run-chr-session` and `%run-chr-session-ep`.
;;;
;;; A hand-built session has no program registrations, so these tests
;;; install the goal tables themselves: `register-goal!` maps the functor
;;; a compiled term carries to its tell procedure, and
;;; `register-short-export!` maps an unqualified caller name to the
;;; qualified functor it resolves to.
;;; --------------------------------------------------------------------------

(define p-qualified 'test__p)
(define q-qualified 'test__q)
(define fail-qualified 'test__fail0)
(define boom-qualified 'test__boom)

;;; `p(X)` binds X to 1 and tells `q(X)`, which binds nothing more.
(define (tell-p s x)
  (%unify s x 1)
  (store-constraint s (create-constraint s 0 (vector x))))

(define (tell-q s x)
  (%unify s x 1))

(define (tell-fail s)
  (%fail s))

;;; A goal that raises a runtime error, for the error-propagation cases.
(define (tell-boom s)
  (%chr-error "boom"))

;;; A session with one constraint type and a goal that binds its argument.
(define (search-session)
  (let ((s (%make-session 1)))
    (register-short-export! s 'p 1 p-qualified)
    (register-short-export! s 'q 1 q-qualified)
    (register-short-export! s 'fail0 0 fail-qualified)
    (register-short-export! s 'boom 0 boom-qualified)
    (register-goal! s p-qualified 1 tell-p #t)
    (register-goal! s q-qualified 1 tell-q #t)
    (register-goal! s fail-qualified 0 tell-fail #t)
    (register-goal! s boom-qualified 0 tell-boom #t)
    s))

(test-group "the search driver"
  (let* ((s (search-session))
         (x (make-var s)))
    (test-assert "solve answers true"
                 (%solve s (make-term p-qualified (vector x))))
    (test-equal "solve commits the goal variable" 1 (deref x)))
  ;; findall copies the template per solution and undoes everything else.
  (let* ((s (search-session))
         (x (make-var s)))
    (test-equal "findall collects a copy per solution"
                "[1]"
                (pretty-term (%findall s x (make-term p-qualified (vector x))))))
  ;; fold_solutions with `continue` walks every solution. The fold
  ;; function is a closure value the callables table can resolve: the
  ;; generated library registers one per lifted lambda, so a hand-built
  ;; session has to do the same. This fold sums the witness, so the
  ;; accumulator shows that the single solution was visited exactly once.
  (let* ((s (search-session))
         (x (make-var s))
         (continue-functor (string->symbol "search__continue"))
         (fold-identity 'test__fold)
         (fold-value (make-term '/ (vector fold-identity 2)))
         (_ (register-callable!
             s '/ fold-identity 2
             (lambda (s copied acc)
               (make-term continue-functor
                          (vector (%add copied acc)))))))
    (test-equal "fold_solutions folds to exhaustion"
                1
                (%fold-solutions s x (make-term p-qualified (vector x))
                                 fold-value 0)))
  ;; fail/0 inside a search is a failed branch, so the search is exhausted.
  (test-assert "fail inside a search is a failed branch, not an error"
               (not (%solve (search-session)
                            (make-term fail-qualified (vector)))))
  ;; ... but outside one it is a loud error.
  (test-equal "fail outside a search is a runtime error"
              "fail/0 outside a search: no enclosing search entry point"
              (error-message
               (lambda () (%fail (search-session)))))
  (test-equal "run_chr_session answers false for a failing goal"
              #f
              (%run-chr-session (search-session)
                                (make-term fail-qualified (vector))))
  ;; run_chr_session_ep propagates a runtime error (it has no catch) —
  ;; a *failure* is a branch failure and stays contained, as in Haskell.
  (test-equal "run_chr_session_ep propagates a runtime error"
              'raised
              (guard (c (#t 'raised))
                (%run-chr-session-ep (search-session)
                                     (make-term boom-qualified (vector)))
                #f))
  (test-equal "run_chr_session_ep answers false for a failed branch"
              #f
              (%run-chr-session-ep (search-session)
                                   (make-term fail-qualified (vector))))

  ;; The commit-time watched-goal check. A commit binds the goal's
  ;; variables *outside* any rule body, so a live stored constraint of the
  ;; calling session that observes one would never be reactivated and its
  ;; rules would silently miss the new value. Both committing entry points
  ;; must refuse, and the refusal must survive the search's own unwind:
  ;; the stored suspension re-stores itself at the end of its activation,
  ;; and a trail entry recorded for that no-op re-store would clear
  ;; `stored` on exit and hide the watcher
  ;; (`test/golden/search_fork/watched_goal_var` and `watched_session`,
  ;; which are `.error` cases the golden harness does not run).
  (let* ((s (search-session))
         (x (make-var s))
         (watcher (create-constraint s 0 (vector x))))
    (store-constraint s watcher)
    (test-equal "solve refuses to bind a watched goal variable"
                (string-append
                 "solve: goal variable is observed by a stored constraint;"
                 " pass a fresh variable and unify after the call")
                (error-message
                 (lambda () (%solve s (make-term p-qualified (vector x))))))
    (test-equal "run_chr_session refuses to bind a watched goal variable"
                (string-append
                 "run_chr_session: goal variable is observed by a stored"
                 " constraint; pass a fresh variable and unify after the call")
                (error-message
                 (lambda ()
                   (%run-chr-session s
                                     (make-term p-qualified (vector x))))))))

;;; --------------------------------------------------------------------------
;;; `%write-term-to-string`
;;;
;;; The writer behind `write_term_to_string/1`, mirroring
;;; `YCHR.Internal.Meta.write_term_to_string` (`prettyValue`, i.e.
;;; `prettyTerm` over an empty alias map). It shares `pretty-term` with
;;; `%print`, so these cases pin the host-call entry point: the returned
;;; value is a *string*, an unbound variable is a success that renders
;;; `_` (not an instantiation failure), and nothing is classified. The
;;; printer's own edge cases live in the `pretty-term` group above.
;;; --------------------------------------------------------------------------

(test-group "%write-term-to-string renders with the surface printer"
  (test-equal "integer" "1" (%write-term-to-string 1))
  (test-equal "negative integer is parenthesized" "(-3)"
              (%write-term-to-string -3))
  (test-equal "float" "1.5" (%write-term-to-string 1.5))
  (test-equal "atom stays bare" "foo" (%write-term-to-string 'foo))
  (test-equal "string is quoted" "\"hi\"" (%write-term-to-string "hi"))
  (test-equal "boolean uses the surface spelling" "true"
              (%write-term-to-string #t))
  (test-equal "compound" "f(1, hello)"
              (%write-term-to-string (make-term 'f (vector 1 'hello))))
  (test-equal "list uses surface syntax" "[1, 2]"
              (%write-term-to-string (%cons 1 (%cons 2 (%nil)))))
  ;; An improper tail is separated by ` | `, matching
  ;; `prettyListTail` in `YCHR.Internal.PExpr` (the cons case above uses
  ;; `, `). This is the shape the `write_term_test`/`improper_list`
  ;; golden case pins end to end.
  (test-equal "improper list tail"
              "[1, 2 | _]"
              (let ((s (fresh-session)))
                (%write-term-to-string
                 (%cons 1 (%cons 2 (make-var s))))))
  ;; The argument is `any`, so an unbound variable is a *success*: it
  ;; renders `_`, the form the reference's `valueToTerm` gives a
  ;; variable with no alias. It must not classify as an instantiation
  ;; failure the way the strict primitives do.
  (test-equal "an unbound variable renders as _"
              "_"
              (let ((s (fresh-session)))
                (%write-term-to-string (make-var s))))
  ;; The result is a string, so a binder can concatenate it rather than
  ;; pretty-printing it back.
  (test-assert "the result is a string"
               (string? (%write-term-to-string 'foo))))

;;; --------------------------------------------------------------------------
;;; `%read-term-from-string`
;;;
;;; The reader behind `read_term_from_string/1`, mirroring
;;; `YCHR.Internal.Meta.read_term_from_string`: the Pratt parser of
;;; `YCHR.Internal.PExpr` driven by the session's operator table,
;;; followed by `termToValue`'s conversion. A session built with
;;; `%make-session`'s short clauses carries `builtin-op-table`, so a
;;; prelude operator such as `+` is a syntax error there — the same
;;; `builtinOps` a hand-built interpreter session gets. The generated
;;; library passes the program's own table as the third argument, which
;;; is what the group below pins.
;;; The first cases mirror `test/YCHR/MetaTest.hs`.
;;; --------------------------------------------------------------------------

;; Read `text` in a fresh session, so each case gets its own variables.
(define (read-term text) (%read-term-from-string (fresh-session) text))

;; A session carrying a program-like table: the operators the strings
;; below spell. Mirrors what the generated library hands to
;; `%make-session`.
(define (table-session entries)
  (%make-session 0 '() (make-op-table entries)))

(test-group "%read-term-from-string parses terms"
  (test-equal "integer" 42 (read-term "42"))
  (test-equal "negative integer" -7 (read-term "-7"))
  (test-equal "float" 1.5 (read-term "1.5"))
  (test-equal "negative float" -1.5 (read-term "-1.5"))
  (test-equal "atom" 'hello (read-term "hello"))
  (test-equal "quoted atom" (string->symbol "hello world")
              (read-term "'hello world'"))
  (test-equal "an embedded quote is doubled and unescaped"
              (string->symbol "a'b")
              (read-term "'a''b'"))
  (test-equal "string" "hello" (read-term "\"hello\""))
  (test-equal "string escapes are unescaped" "1\n2" (read-term "\"1\\n2\""))
  ;; A 0-arity compound collapses to an atom, as `termToValue` does.
  (test-equal "an empty argument list collapses to an atom" 'f (read-term "f()"))
  (test-equal "compound prints in surface syntax"
              "f(1, hello)"
              (pretty-term (read-term "f(1, hello)")))
  (test-equal "nested compound prints in surface syntax"
              "f(g(1), h(2, 3))"
              (pretty-term (read-term "f(g(1), h(2, 3))")))
  (test-equal "list prints in surface syntax"
              "[1, 2, 3]"
              (pretty-term (read-term "[1, 2, 3]")))
  ;; The list functors are the parser's `.` / `[]`, not the prelude's
  ;; canonicalized `prelude__.` / `prelude__[]`; the pretty-printer
  ;; accepts both, so this only shows up structurally.
  (let ((l (read-term "[1, 2, 3]")))
    (test-equal "the list functor is the bare dot"
                (string->symbol ".")
                (term-functor l))
    (test-equal "the list ends in the bare nil atom"
                (string->symbol "[]")
                (get-arg (get-arg (get-arg l 1) 1) 1))))

(test-group "%read-term-from-string reads booleans"
  (test-equal "true" #t (read-term "true"))
  (test-equal "false" #f (read-term "false"))
  (test-equal "prelude:true" #t (read-term "prelude:true"))
  (test-equal "prelude:false" #f (read-term "prelude:false"))
  (test-assert "a parsed true is a native boolean"
               (boolean? (read-term "true"))))

(test-group "%read-term-from-string reads variables"
  (test-assert "a variable is an unbound variable" (var? (read-term "X")))
  (test-assert "a wildcard is an unbound variable" (var? (read-term "_")))
  (let ((t (read-term "f(X, X)")))
    (test-assert "a repeated name is one shared variable"
                 (eq? (get-arg t 0) (get-arg t 1))))
  (let ((t (read-term "f(X, Y)")))
    (test-assert "different names are different variables"
                 (not (eq? (get-arg t 0) (get-arg t 1)))))
  (let ((t (read-term "f(_, _)")))
    (test-assert "each wildcard is a distinct variable"
                 (not (eq? (get-arg t 0) (get-arg t 1))))))

(test-group "%read-term-from-string keeps qualified names in colon form"
  (test-equal "a qualified atom" (string->symbol "m:f") (read-term "m:f"))
  (test-equal "a qualified functor" (string->symbol "m:f")
              (term-functor (read-term "m:f(1)")))
  (test-equal "a qualified compound prints like the reference"
              "'m:f'(1)"
              (pretty-term (read-term "m:f(1)"))))

(test-group "%read-term-from-string parses infix operators"
  (let ((t (read-term "a <=> b")))
    (test-equal "<=> is the functor" (string->symbol "<=>") (term-functor t))
    (test-equal "<=> takes two arguments" 2 (vector-length (term-args t))))
  (let ((t (read-term "a = b")))
    (test-equal "= is the functor" (string->symbol "=") (term-functor t))
    (test-equal "= takes two arguments" 2 (vector-length (term-args t))))
  ;; `,` is xfy, so a chain nests to the right.
  (let ((t (read-term "a, b, c")))
    (test-equal "a comma chain is right-nested"
                (string->symbol ",")
                (term-functor (get-arg t 1)))))

(test-group "%read-term-from-string parses the rest of the grammar"
  ;; `%` starts a line comment, as in source.
  (test-equal "a line comment is skipped" 'hello (read-term "hello% comment"))
  ;; `fun(...) -> body end` desugars to the reference's `->` compound,
  ;; with the parameter list as a `fun` compound.
  (let ((t (read-term "fun(X, Y) -> X end")))
    (test-equal "a lambda is an -> compound" (string->symbol "->") (term-functor t))
    (test-equal "the lambda parameters are a fun compound"
                (string->symbol "fun")
                (term-functor (get-arg t 0)))
    (test-equal "the lambda parameter list has both parameters"
                2
                (vector-length (term-args (get-arg t 0)))))
  ;; Identifiers may contain non-ASCII letters (`Ll`/`Lu` and the
  ;; `Lt`/`Lm`/`Lo`/`Nl`/`No` families).
  (test-equal "a unicode identifier" (string->symbol "café") (read-term "café"))
  ;; Sharing is by name across the whole term, not just siblings.
  (let ((t (read-term "f(g(X), h(X))")))
    (test-assert "sharing reaches nested occurrences"
                 (eq? (get-arg (get-arg t 0) 0)
                      (get-arg (get-arg t 1) 0))))
  ;; A non-breaking space is `Data.Char.isSpace`; a line separator is
  ;; not, so the two backends agree on which trailing whitespace is
  ;; skipped.
  (test-equal "a Zs character is whitespace" 'a
              (read-term (string-append "a" (string #\x00a0))))
  (test-equal "a line separator is not whitespace" 'general
              (failure-kind
               (lambda () (read-term (string-append "a" (string #\x2028)))))))

(test-group "%read-term-from-string uses the session's operator table"
  ;; The table is the session's, exactly as `SessionEnv.opTable` is the
  ;; interpreter's: a string can spell any operator the session lists,
  ;; and one it does not list is a parse error.
  (let ((s (table-session '((500 yfx "+") (500 yfx "++")))))
    (test-equal "a prelude operator the session lists is readable"
                "1 + 2"
                (pretty-term (%read-term-from-string s "1 + 2")))
    (test-equal "an operator the program declares is readable"
                (string->symbol "++")
                (term-functor (%read-term-from-string s "a ++ b")))
    (test-equal "an operator the session does not list is rejected"
                'general
                (failure-kind
                 (lambda () (%read-term-from-string s "a <=> b"))))))

(test-group "%read-term-from-string rejects malformed input"
  ;; Both the empty input and a syntax error are general runtime errors:
  ;; there is no value the caller could have meant. The short
  ;; `%make-session` clauses install `builtin-op-table`, so a prelude
  ;; operator is not readable in a hand-built session — the same
  ;; `builtinOps` `initSessionEnv` gives a hand-built interpreter
  ;; session.
  (test-equal "empty input" 'general (failure-kind (lambda () (read-term ""))))
  (test-equal "a prelude operator is not readable" 'general
              (failure-kind (lambda () (read-term "1 + 2"))))
  (test-equal "unterminated compound" 'general
              (failure-kind (lambda () (read-term "f("))))
  (test-equal "a dangling comma in arguments" 'general
              (failure-kind (lambda () (read-term "f(a,)"))))
  (test-equal "a dangling comma in a list" 'general
              (failure-kind (lambda () (read-term "[a,]"))))
  (test-equal "trailing input" 'general
              (failure-kind (lambda () (read-term "f(1) x"))))
  (test-equal "a bare dot" 'general
              (failure-kind (lambda () (read-term "."))))
  ;; `end` is a prefix operator above `maxPrec`, so it is never a term.
  (test-equal "a bare end is rejected" 'general
              (failure-kind (lambda () (read-term "end"))))
  ;; `<=>` is xfx: it cannot chain.
  (test-equal "an xfx operator does not chain" 'general
              (failure-kind (lambda () (read-term "a <=> b <=> c")))))

(test-group "%read-term-from-string classifies its argument"
  (let ((s (fresh-session)))
    (test-equal "an unbound argument is an instantiation failure" 'inst
                (failure-kind
                 (lambda () (%read-term-from-string s (make-var s))))))
  (test-equal "a bound non-string is a general failure" 'general
              (failure-kind (lambda () (%read-term-from-string (fresh-session) 1)))))

;;; --------------------------------------------------------------------------
;;; `%read-term-from-string` resolves function references
;;;
;;; `fun name/arity` is surface syntax for a first-class reference, as in
;;; the reference reader: the parsed shape is rewritten to the canonical
;;; `/`(flat-name, arity) closure, resolving the name against the
;;; session's callables table. Without a renamer the module of an
;;; unqualified name is not known, so resolution is program-wide; a
;;; qualified `module:name` picks one exactly. An unknown or ambiguous
;;; name is a general runtime error. Mirrors `test/YCHR/MetaTest.hs` and
;;; the `read_term_funref_test` golden directory.
;;; --------------------------------------------------------------------------

;; A session whose callables table names two function references: one
;; under `prelude:` reached by its base name, one under `m:` reached by
;; its qualified spelling.
(define (funref-session)
  (let ((s (fresh-session)))
    (register-callable! s '/ (string->symbol "prelude:double") 1
                        (lambda (s a) (* 2 a)))
    (register-callable! s '/ (string->symbol "m:inc") 1
                        (lambda (s a) (+ a 1)))
    s))

;; A session with two same-base references in different modules, which
;; an unqualified name resolves ambiguously.
(define (ambiguous-funref-session)
  (let ((s (fresh-session)))
    (register-callable! s '/ (string->symbol "a:clash") 1 (lambda (s a) a))
    (register-callable! s '/ (string->symbol "b:clash") 1 (lambda (s a) a))
    s))

(test-group "%read-term-from-string resolves function references"
  (let ((s (funref-session)))
    (let ((t (%read-term-from-string s "fun double/1")))
      (test-equal "an unqualified name resolves to its flat identity"
                  (string->symbol "prelude:double")
                  (get-arg t 0))
      (test-equal "the resolved reference has the closure functor"
                  '/ (term-functor t))
      (test-equal "the resolved reference records the arity" 1 (get-arg t 1)))
    (test-equal "a qualified name resolves exactly"
                (string->symbol "m:inc")
                (get-arg (%read-term-from-string s "fun m:inc/1") 0))
    (let ((t (%read-term-from-string s "wrap(fun double/1)")))
      (test-equal "a nested reference resolves" 'wrap (term-functor t))
      (let ((inner (get-arg t 0)))
        (test-equal "the nested argument is the closure"
                    '/ (term-functor inner))
        (test-equal "the nested closure carries the flat identity"
                    (string->symbol "prelude:double")
                    (get-arg inner 0))))
    (test-equal "an unknown name is a general error" 'general
                (failure-kind
                 (lambda () (%read-term-from-string s "fun nope/1"))))
    (test-equal "an unknown name reports its spelling"
                "read_term_from_string: unknown function 'nope/1'"
                (error-message
                 (lambda () (%read-term-from-string s "fun nope/1"))))
    (let ((t (%read-term-from-string s "quote(fun double/1)")))
      (test-equal "a reference inside quote resolves too" 'quote (term-functor t))
      (test-equal "the quoted argument is the closure"
                  '/ (term-functor (get-arg t 0)))))
  (test-equal "an ambiguous name is a general error" 'general
              (failure-kind
               (lambda ()
                 (%read-term-from-string (ambiguous-funref-session)
                                         "fun clash/1"))))
  (test-equal "an ambiguous name reports its candidates"
              (string-append
               "read_term_from_string: ambiguous function reference 'clash/1'"
               " (could be: a:clash/1, b:clash/1)")
              (error-message
               (lambda ()
                 (%read-term-from-string (ambiguous-funref-session)
                                         "fun clash/1"))))
  ;; A `fun` that is not a reference spelling stays data: a variable
  ;; name, a non-literal name, and a lambda's parameter list.
  (test-equal "a variable name stays data" 'fun
              (term-functor (read-term "fun X/1")))
  (test-equal "a non-literal name stays data" 'fun
              (term-functor (read-term "fun f(X)/1")))
  (test-equal "a lambda is not mistaken for a reference"
              (string->symbol "->")
              (term-functor (read-term "fun(x, y) -> x end"))))

;;; --------------------------------------------------------------------------
;;; `deep-eval-value` arguments: every argument is walked the same way
;;;
;;; A compound is called when its (functor, arity) is registered and
;;; rebuilt when it is not, so an argument that is data is walked into
;;; rather than dispatched. A list argument therefore keeps its shape —
;;; it is not mistaken for a call to `prelude__.` — while a call stored
;;; inside it is still evaluated, which is what inline evaluation does.
;;; --------------------------------------------------------------------------

;; A session with one unary identity function registered, so a compound
;; can be passed through a declared call unchanged.
(define (identity-session)
  (let ((s (fresh-session)))
    (register-evaluable! s 'user__id 1 (lambda (s a) a))
    s))

(test-group "host functor deep-eval arguments"
  ;; The list argument is data, so the cons cells are rebuilt as cons
  ;; cells; the answer is a pair, not an error about `prelude__.`.
  (let ((r (deep-eval-value
            (identity-session)
            (make-term 'user__id
                       (vector (%cons 1 (%cons 2 (%nil))))))))
    (test-assert "a list argument stays a list" (pair? r))
    (test-equal "and keeps its elements" 2 (cadr r)))
  ;; A registered call in argument position is evaluated. `host__+`
  ;; rather than `prelude__+`: the latter's evaluables entry is
  ;; registered by a generated program, which `fresh-session` does not
  ;; build, while the prelude host-call table is always present.
  (test-equal "a declared call argument is evaluated"
              2
              (deep-eval-value (identity-session)
                               (make-term 'user__id
                                          (vector (make-term 'host__+
                                                             (vector 1 1))))))
  ;; A bound variable inside a data argument is dereferenced and then
  ;; walked, so a call behind it is evaluated too.
  (let* ((s (identity-session))
         (x (make-var s))
         (y (make-var s)))
    (%unify s x 7)
    (%unify s y (make-term 'host__+ (vector 1 1)))
    (test-equal "a variable inside a data argument is dereferenced"
                7
                (get-arg (deep-eval-value
                          s
                          (make-term 'user__id
                                     (vector (make-term 'pair (vector x 2)))))
                         0))
    (test-equal "a call behind a variable inside data is evaluated"
                2
                (get-arg (deep-eval-value
                          s
                          (make-term 'user__id
                                     (vector (make-term 'pair (vector y 2)))))
                         1)))
  ;; The outermost compound needs no procedure either: a constructor
  ;; term reached through a variable is a value, like the inline form.
  (test-equal "an outer constructor is a value"
              "pair(1, 2)"
              (pretty-term
               (deep-eval-value (fresh-session)
                                (make-term 'pair (vector 1 2))))))

;;; --------------------------------------------------------------------------
;;; `deep-eval-value` on atoms: a nullary function is reached through one
;;;
;;; A zero-arity compound is an atom at run time, and the atom keeps the
;;; function's mangled name — the key the evaluables table holds at arity
;;; 0 — so the walk calls it instead of passing it through. Only that
;;; table is consulted: the prelude host-call table is not asked at
;;; arity 0, so a bare host name that reached a value as an atom stays a
;;; name rather than becoming a call.
;;; --------------------------------------------------------------------------

;; A session with a nullary function registered under the functor a
;; stored `user:zero` carries.
(define (nullary-session)
  (let ((s (fresh-session)))
    (register-evaluable! s 'user__zero 0 (lambda (s) 42))
    s))

(test-group "nullary atom deep-eval"
  (test-equal "a registered nullary name is called"
              42
              (deep-eval-value (nullary-session) 'user__zero))
  (test-equal "the atom is reached inside data, like any call"
              42
              (get-arg (deep-eval-value
                        (nullary-session)
                        (make-term 'user__pair (vector 'user__zero 1)))
                       0))
  (test-equal "an unregistered atom is data"
              'user__one
              (deep-eval-value (nullary-session) 'user__one))
  ;; Arity 0 is not asked of the host table, so a bare host name is data
  ;; even though `copy_term` is registered at arity 1.
  (test-equal "a bare host name atom is data"
              'copy_term
              (deep-eval-value (fresh-session) 'copy_term))
  ;; The empty list is the atom `prelude__[]`, and no evaluable is
  ;; registered for it.
  (test-equal "the nil atom is data"
              '()
              (deep-eval-value (identity-session) '())))

;;; --------------------------------------------------------------------------
;;; `%apply-closure`
;;; --------------------------------------------------------------------------

(test-group "%apply-closure"
  (test-equal "function reference dispatches"
              10
              (%apply-closure (closure-session)
                              (funref-closure prelude-double 1)
                              5))
  (test-equal "arity mismatch is a general failure"
              'general
              (failure-kind
               (lambda ()
                 (%apply-closure (closure-session)
                                 (funref-closure prelude-double 1)
                                 5 6))))
  ;; The same identity *is* registered at arity 2, so this fails only
  ;; because the lookup uses the arity the closure records. Dropping that
  ;; check would resolve it to the binary procedure and answer 11.
  (test-equal "the arity the closure records selects the procedure"
              11
              (%apply-closure (closure-session)
                              (funref-closure prelude-double 2)
                              5 6))
  (test-equal "lifted lambda dispatches with its captures"
              15
              (%apply-closure (closure-session)
                              (make-term '__closure (vector 'm__lambda_0 'src 10))
                              5))
  ;; The generated dispatchers read the header fields through `deref`
  ;; (their `equal?/chr` comparisons did), so a bound header field
  ;; still dispatches.
  (let* ((s (closure-session))
         (ident (make-var s))
         (arity (make-var s)))
    (%unify s ident prelude-double)
    (%unify s arity 1)
    (test-equal "a bound header field still dispatches"
                10
                (%apply-closure s (make-term '/ (vector ident arity)) 5)))
  (test-equal "unknown identity is a general failure"
              'general
              (failure-kind
               (lambda ()
                 (%apply-closure (closure-session)
                                 (funref-closure prelude-nope 1)
                                 5))))
  (test-equal "unbound closure is an instantiation failure"
              'inst
              (failure-kind
               (lambda () (%apply-closure (closure-session) (fresh-var) 5))))
  (test-equal "a non-closure is a general failure"
              'general
              (failure-kind (lambda () (%apply-closure (closure-session) 5 1))))
  (test-equal "a data term with a closure-looking field is not a closure"
              'general
              (failure-kind
               (lambda ()
                 (%apply-closure (closure-session)
                                 (make-term 'pair (vector prelude-double 1))
                                 5))))
  ;; A `fun name/arity` term built at run time — here directly, and by
  ;; `list_to_compound` in the `dynamic_funref_test` golden — is resolved
  ;; at the dispatch site, so it is callable like a reader-produced
  ;; reference. The term keeps its surface shape.
  (let ((dynamic
         (lambda (name arity)
           (make-term 'fun
                      (vector (make-term '/ (vector name arity)))))))
    (test-equal "a dynamic fun term resolves its unqualified name"
                10
                (%apply-closure (closure-session)
                                (dynamic 'double 1)
                                5))
    (test-equal "a dynamic fun term resolves a qualified name"
                10
                (%apply-closure (closure-session)
                                (dynamic prelude-double 1)
                                5))
    (test-equal "a dynamic fun term at the wrong arity is a general failure"
                'general
                (failure-kind
                 (lambda ()
                   (%apply-closure (closure-session)
                                   (dynamic 'double 1)
                                   5 6))))
    (test-equal "a dynamic fun term with an unknown name is a general failure"
                'general
                (failure-kind
                 (lambda ()
                   (%apply-closure (closure-session)
                                   (dynamic 'nope 1)
                                   5))))
    ;; The inner fields are read through their bindings, like a closure's
    ;; header fields, so a term whose name is a bound variable resolves.
    (let* ((s (closure-session))
           (ident (make-var s))
           (term (make-term 'fun (vector (make-term '/ (vector ident 1))))))
      (%unify s ident 'double)
      (test-equal "a dynamic fun term derefs a bound name field"
                  10
                  (%apply-closure s term 5)))))

;;; --------------------------------------------------------------------------
;;; `%tell-term` — the dynamic `tell/N` construct
;;;
;;; Mirrors `tellTerm` in the Haskell interpreter. The goal's functor, the
;;; calling module and the total arity key the tellables table; an atom
;;; goal has no arguments of its own, a compound goal's come before the
;;; appended ones. Pinned here because the golden harness runs positive
;;; cases only.
;;; --------------------------------------------------------------------------

;; A session where module `m` can tell `c/2` under its bare and its
;; qualified spelling. The tell procedure answers its arguments, so a
;; test can see what was passed.
(define (tell-session)
  (let ((s (fresh-session))
        (proc (lambda (s a b) (list a b))))
    (register-tellable! s "m" 'c 2 proc)
    (register-tellable! s "m" (string->symbol "m__c") 2 proc)
    s))

(test-group "%tell-term"
  (test-equal "a compound goal's arguments come first"
              '(1 2)
              (%tell-term (tell-session) "m" (make-term 'c (vector 1)) 2))
  (test-equal "an atom goal takes only the appended arguments"
              '(1 2)
              (%tell-term (tell-session) "m" 'c 1 2))
  (test-equal "a qualified functor resolves"
              '(1 2)
              (%tell-term (tell-session)
                          "m"
                          (make-term (string->symbol "m__c") (vector 1 2))))
  (test-equal "another module cannot reach it"
              "tell: no constraint c/2 is visible in module other"
              (error-message
               (lambda ()
                 (%tell-term (tell-session) "other" (make-term 'c (vector 1 2))))))
  (test-equal "a miss names the qualified spelling"
              "tell: no constraint m:d/0 is visible in module m"
              (error-message
               (lambda () (%tell-term (tell-session) "m" (string->symbol "m__d")))))
  (test-equal "an unbound goal is an instantiation failure"
              'inst
              (failure-kind (lambda () (%tell-term (tell-session) "m" (fresh-var)))))
  (test-equal "a number is a general failure"
              'general
              (failure-kind (lambda () (%tell-term (tell-session) "m" 42))))
  (test-equal "a list is not a constraint term"
              "tell: goal is not a constraint term"
              (error-message
               (lambda ()
                 (%tell-term (tell-session)
                             "m"
                             (make-term (string->symbol "prelude__.")
                                        (vector 'c (string->symbol "prelude__[]"))))))))

;;; --------------------------------------------------------------------------
;;; `%tell-term`'s origin-less tier
;;;
;;; The tier a prelude rule needs: it is handed goals named by its caller,
;;; which its own module cannot name. `register-tellable-anywhere!` fills
;;; it, `%tell-term` consults it only from the prelude and only after the
;;; scoped lookup misses, and more than one procedure for a pair is
;;; reported as ambiguous. Mirrors `tellTerm` in the Haskell interpreter.
;;; --------------------------------------------------------------------------

;; A session where `c/2` is tellable origin-less under two short
;; spells — the shape a non-ASCII name registers — and `d/2` scoped to
;; module `m` only.
(define (anywhere-session)
  (let ((s (fresh-session))
        (proc (lambda (s a b) (list a b))))
    (register-tellable-anywhere! s 'c 2 proc)
    (register-tellable-anywhere! s (string->symbol "m__c") 2 proc)
    (register-tellable! s "m" 'd 2 proc)
    s))

(test-group "%tell-term origin-less tier"
  (test-equal "the prelude reaches a bare goal through it"
              '(1 2)
              (%tell-term (anywhere-session) "prelude" 'c 1 2))
  (test-equal "a scoped miss in another module does not"
              "tell: no constraint c/2 is visible in module other"
              (error-message
               (lambda () (%tell-term (anywhere-session) "other" 'c 1 2))))
  (test-equal "a qualified goal keeps the scoped spelling"
              '(1 2)
              (%tell-term (anywhere-session) "m" 'd 1 2))
  (test-equal "the scoped entry wins over the tier"
              '(1 2)
              (%tell-term (anywhere-session) "m" 'd 1 2))
  (test-equal "two providers for a pair are ambiguous"
              "tell: constraint c/2 is ambiguous between m:c, n:c"
              (let ((s (fresh-session)))
                ;; The table holds the candidates' tell procedures; the
                ;; error names the constraints those procedure *names*
                ;; implement, so the pair is built as symbols, the shape
                ;; the compiler registers.
                (hashtable-set! (session-tellables-unqualified s)
                                (cons 'c 2)
                                (list 'tell_m__c2 'tell_n__c2))
                (error-message (lambda () (%tell-term s "prelude" 'c 1 2))))))

;;; --------------------------------------------------------------------------
;;; Flat compounds through the runtime: =.., deep-deref, copy_term
;;; --------------------------------------------------------------------------

(test-group "flat compounds in the runtime"
  (define (args-up-to n)
    (let ((v (make-vector n)))
      (do ((i 0 (+ i 1))) ((= i n) v) (vector-set! v i (+ i 1)))))

  (test-group "=.. round trip at every arity"
    (do ((n 1 (+ n 1))) ((> n 11))
      (let* ((t (make-term 'f (args-up-to n)))
             (l (%compound-to-list t))
             (back (%list-to-compound l)))
        (test-eqv "list length" (+ n 1) (length l))
        (test-eq "head" 'f (car l))
        (test-assert "back" (equal?/chr t back))
        (test-eqv "arity" n (term-arity back)))))

  (test-group "deep-deref of nested flat compounds"
    (let* ((s (fresh-session))
           (x (make-var s)) (y (make-var s))
           (t (make-term 'g (vector x (make-term 'h (vector 1 y 3))
                                    (make-term 'k (args-up-to 9))))))
      (%unify s x (make-term 'p (vector y)))
      (%unify s y 7)
      (let ((d (deep-deref t)))
        (test-assert "no variables left" (%ground? d))
        (test-assert "equal"
                     (equal?/chr
                      d
                      (make-term 'g (vector (make-term 'p (vector 7))
                                            (make-term 'h (vector 1 7 3))
                                            (make-term 'k (args-up-to 9)))))))))

  (test-group "copy_term keeps sharing in a flat compound"
    (let* ((s (fresh-session)) (x (make-var s))
           (c (%copy-term s (make-term 'f (vector x 1 x)))))
      (test-assert "fresh var" (var? (get-arg c 0)))
      (test-assert "not the original" (not (eq? x (get-arg c 0))))
      (test-eq "shared" (get-arg c 0) (get-arg c 2)))))

;; `is` evaluates nested calls left to right, as the interpreter does.
(test-group "deep-eval argument order"
  (let* ((s (fresh-session)) (seen '()))
    (register-evaluable! s 'user__pair 3 (lambda (s a b c) (list a b c)))
    (register-evaluable! s 'user__tick 1
                         (lambda (s a) (set! seen (cons a seen)) a))
    (deep-eval-value s (make-term 'user__pair
                                  (vector (make-term 'user__tick (vector 1))
                                          (make-term 'user__tick (vector 2))
                                          (make-term 'user__tick (vector 3)))))
    (test-equal "order" '(1 2 3) (reverse seen))))

(test-end "runtime")
