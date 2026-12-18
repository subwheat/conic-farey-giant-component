PY ?= python3
S7X = 3000 10000 30000 100000 300000 1000000 3000000

.PHONY: all data tables figures pdf check clean sums lean

all: data tables figures pdf sums

data:
	cd scripts && $(PY) fibre.py
	cd scripts && $(PY) constants.py ../data/constants.json
	cd scripts && $(PY) classes.py ../data/classes_check.csv > ../data/classes_check.txt
	cd scripts && $(PY) connectivity_check.py ../data/connectivity_check.csv > /dev/null
	cd scripts && $(PY) thresholds.py 7 $(S7X) --csv ../data/thresholds_S7.csv > ../data/thresholds_S7.log
	cd scripts && for S in 23 31 1 17 41; do $(PY) thresholds.py $$S 3000000 --csv ../data/thresholds_S$$S.csv > ../data/thresholds_S$$S.log; done

check:   # quick: generators agree, all-pairs thresholds agree (X <= 30000)
	cd scripts && $(PY) fibre.py && $(PY) thresholds.py 7 3000 10000 30000 --allpairs

tables:
	cd scripts && $(PY) make_numbers.py

figures:
	cd scripts && $(PY) figures.py

pdf:
	cd paper && pdflatex -interaction=nonstopmode main.tex > /dev/null && pdflatex -interaction=nonstopmode main.tex > /dev/null

lean:    # check every Lean proof and print the axioms used (propext, Classical.choice, Quot.sound only)
	cd lean && lake exe cache get && lake build && lake env lean CheckPoisson.lean

sums:
	find . -type f ! -path './.git/*' ! -path '*/__pycache__/*' ! -path './lean/.lake/*' ! -name SHA256SUMS ! -path './paper/main.aux' ! -path './paper/main.log' ! -path './paper/main.out' ! -path './paper/main.toc' | sort | xargs sha256sum > SHA256SUMS

clean:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
