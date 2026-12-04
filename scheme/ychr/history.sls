;;;; Propagation history for the CHR Scheme runtime.
(library (ychr history)
  (export add-history!
          not-in-history?)
  (import (rnrs)
          (ychr session)
          (ychr trail))

  ;;; A forking search shares the history hashtable, so a branch's
  ;;; record has to come off when the branch is undone. While a branch
  ;;; runs, keys are only added, and the `not-in-history?` test in front
  ;;; of every fire means a rule never records a key that is already
  ;;; there. So deleting the key restores the caller's history exactly.
  (define (add-history! s rule-name ids)
    (let ((key (cons rule-name ids)))
      (when (trail-active?)
        (trail-push! (lambda () (hashtable-delete! (session-history s) key))))
      (hashtable-set! (session-history s) key #t)))

  (define (not-in-history? s rule-name ids)
    (not (hashtable-contains? (session-history s) (cons rule-name ids))))
)
