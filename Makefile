export SOURCE_DATE_EPOCH = 1798444800
export FORCE_SOURCE_DATE = 1

.PHONY: pdf check
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build high.tex
	cp build/high.pdf paper/high.pdf

check:
	python3 -B check.py
