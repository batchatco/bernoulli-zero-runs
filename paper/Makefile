# Two passes for cross-references. Override DOCS to build one document.
DOCS ?= main
RUNNER ?= podman
TEX_IMAGE ?= docker.io/texlive/texlive@sha256:51a1e21b72829eca6a195c37715505fc441585786ae52ebef0f20da334c2efa7
export SOURCE_DATE_EPOCH ?= 1798502400
export FORCE_SOURCE_DATE = 1
PDFLATEX = pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error
BUILD = for doc in $(DOCS); do for pass in 1 2; do $(PDFLATEX) "$$doc.tex"; done; done

.PHONY: all pdf local clean realclean
all: pdf
pdf:
	$(RUNNER) run --rm --network=none --security-opt label=disable \
		-v "$(CURDIR)":/work -w /work -e SOURCE_DATE_EPOCH -e FORCE_SOURCE_DATE \
		$(TEX_IMAGE) sh -ec '$(BUILD)'
local:
	sh -ec '$(BUILD)'
clean:
	rm -f $(foreach ext,aux bbl blg fdb_latexmk fls log out synctex.gz toc,$(addsuffix .$(ext),$(DOCS)))
realclean: clean
	rm -f $(addsuffix .pdf,$(DOCS))
