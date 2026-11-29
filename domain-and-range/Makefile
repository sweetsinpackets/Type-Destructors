# Builds both developments with coq_makefile.  Tested with Coq 8.18.0.
#
#   make          build domrange/ and hk_domrange/, printing the axioms of
#                 every headline result (see README.md, "Expected output")
#   make clean    remove all build products

DIRS := domrange hk_domrange

.PHONY: all clean $(DIRS)

all: $(DIRS)

$(DIRS):
	cd $@ && coq_makefile -f _CoqProject -o CoqMakefile && $(MAKE) -f CoqMakefile

clean:
	for d in $(DIRS); do \
	  if [ -f $$d/CoqMakefile ]; then $(MAKE) -C $$d -f CoqMakefile cleanall; fi; \
	  rm -f $$d/CoqMakefile $$d/CoqMakefile.conf $$d/.CoqMakefile.d $$d/.lia.cache; \
	done
