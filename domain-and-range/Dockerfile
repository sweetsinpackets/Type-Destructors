# Ubuntu 22.04 + opam + OCaml 4.14.1 + Coq 8.18.0, with the proofs in
# /root/artifact (not yet compiled: run `make` inside the container).
# Build and run instructions: README.md, "Option A: Docker".
FROM ubuntu:22.04
WORKDIR /root
ARG DEBIAN_FRONTEND=noninteractive
ENV OPAMYES=1
RUN apt-get update && apt-get install -y opam make && apt-get clean
RUN opam init --auto-setup --disable-sandboxing --bare
RUN opam switch create domrange 4.14.1
RUN opam pin add coq 8.18.0 --confirm-level=unsafe-yes
ENV PATH=/root/.opam/domrange/bin:$PATH
SHELL ["/bin/bash", "-l", "-c"]
COPY Makefile README.md /root/artifact/
COPY domrange /root/artifact/domrange
COPY hk_domrange /root/artifact/hk_domrange
WORKDIR /root/artifact
ENTRYPOINT ["/bin/bash", "-l"]
