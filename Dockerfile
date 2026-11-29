# Start a base python image
FROM python:3.9

# The /app directory is as the main application directory
WORKDIR /app

# Copy local directories to the current local directory (/app)
COPY ./python ./python

# Install 
COPY requirements.txt /tmp/requirements.txt
RUN pip install --no-cache-dir -r /tmp/requirements.txt

ENV PYTHONPATH=/app

# Start the app
CMD [ "python", "python/exact_reward_hypothesis.py" ]